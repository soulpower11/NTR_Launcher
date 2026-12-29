/*
    NitroHax -- Cheat tool for the Nintendo DS
    Copyright (C) 2008  Michael "Chishm" Chisholm

    This program is free software: you can redistribute it and/or modify
    it under the terms of the GNU General Public License as published by
    the Free Software Foundation, either version 3 of the License, or
    (at your option) any later version.

    This program is distributed in the hope that it will be useful,
    but WITHOUT ANY WARRANTY; without even the implied warranty of
    MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
    GNU General Public License for more details.

    You should have received a copy of the GNU General Public License
    along with this program.  If not, see <http://www.gnu.org/licenses/>.
*/

#include "read_card.h"

#include <nds.h>
#include <nds/arm9/cache.h>
#include <nds/dma.h>
#include <nds/card.h>
#include <string.h>

#include "encryption.h"
#include "tonccpy.h"
#include "launcherData.h"

enum {
	ERR_NONE         = 0x00,
	ERR_STS_CLR_MEM  = 0x01,
	ERR_STS_LOAD_BIN = 0x02,
	ERR_STS_HOOK_BIN = 0x03,
	ERR_STS_START    = 0x04,
	// initCard error codes:
	ERR_LOAD_NORM = 0x11,
	ERR_LOAD_OTHR = 0x12,
	ERR_SEC_NORM  = 0x13,
	ERR_SEC_OTHR  = 0x14,
	ERR_LOGO_CRC  = 0x15,
	ERR_HEAD_CRC  = 0x16,
} ERROR_CODES;

// NAND Card commands
// https://problemkaputt.de/gbatek-ds-cartridge-nand.htm
#define CARD_CMD_NAND_WRITE_BUFFER   0x81
#define CARD_CMD_NAND_COMMIT_BUFFER  0x82
#define CARD_CMD_NAND_DISCARD_BUFFER 0x84
#define CARD_CMD_NAND_WRITE_ENABLE   0x85
#define CARD_CMD_NAND_ROM_MODE       0x8B
#define CARD_CMD_NAND_RW_MODE        0xB2
#define CARD_CMD_NAND_READ_STATUS    0xD6
#define CARD_CMD_NAND_UNKNOWN        0xBB
#define CARD_CMD_NAND_READ_ID        0x94

typedef union {	char title[4]; u32 key; } GameCode;

static bool twlBlowfish = false;
static bool normalChip = false;	// As defined by GBAtek, normal chip secure area is accessed in blocks of 0x200, other chip in blocks of 0x1000
static u32 portFlags = 0;
static u32 headerData[0x1000/sizeof(u32)] = {0};
static u32 secureArea[CARD_SECURE_AREA_SIZE/sizeof(u32)] = {0};
static u32 iCardId;
static bool noSlotCrypto = true;

static bool nandChip = false;
static int nandSection = -1; // -1 = ROM, above that is the current 128 KiB section in RW
u32 cardNandRomEnd = 0;
u32 cardNandRwStart = 0;

static const u8 cardSeedBytes[] = { 0xE8, 0x4D, 0x5A, 0xB1, 0x17, 0x8F, 0x99, 0xD5 };

void ResetSlot() {
	// Reset card slot
	if((REG_SCFG_MC != 0x11) && (REG_SCFG_MC != 0x10)) {
		disableSlot1();
		for(int i = 0; i < 15; i++)swiWaitForVBlank();
	}
	enableSlot1();
	for(int i = 0; i < 20; i++)swiWaitForVBlank();
	REG_ROMCTRL = CARD_nRESET;
	for(int i = 0; i < 15; i++)swiWaitForVBlank();
	
}

//---------------------------------------------------------------------------------
// https://github.com/devkitPro/libnds/blob/105d4943dbac8f2bd99a47b22cd3ed48f96af083/source/common/card.c#L47-L62
// but modified to write if CARD_WR is set.
static void cardPolledTransferWrite(u32 flags, u32 *buffer, u32 length, const u8 *command) {
//---------------------------------------------------------------------------------
	cardWriteCommand(command);
	REG_ROMCTRL = flags | CARD_BUSY;
	u32 * target = buffer + length;
	do {
		// Read/write data if available
		if (REG_ROMCTRL & CARD_DATA_READY) {
			if (flags & CARD_WR) { // Write
				if (NULL != buffer && buffer < target)
					REG_CARD_DATA_RD = *buffer++;
				else
					REG_CARD_DATA_RD = 0;
			} else { // Read
				u32 data = REG_CARD_DATA_RD;
				if (NULL != buffer && buffer < target)
					*buffer++ = REG_CARD_DATA_RD;
				else
					(void)data;
			}
		}
	} while (REG_ROMCTRL & CARD_BUSY);
}

static void decryptSecureArea (u32 gameCode, u32* secureArea, int iCardDevice) {
	init_keycode (gameCode, 2, 8, iCardDevice);
	crypt_64bit_down (secureArea);
	init_keycode (gameCode, 3, 8, iCardDevice);
	for (int i = 0; i < 0x200; i+= 2)crypt_64bit_down (secureArea + i);
}

static struct {
	unsigned int iii;
	unsigned int jjj;
	unsigned int kkkkk;
	unsigned int llll;
	unsigned int mmm;
	unsigned int nnn;
} key1data;


static void initKey1Encryption (u8* cmdData, int iCardDevice) {
	key1data.iii = rand() & 0x00000fff;
	key1data.jjj = rand() & 0x00000fff;
	key1data.kkkkk = rand() & 0x000fffff;
	key1data.llll = rand() & 0x0000ffff;
	key1data.mmm = rand() & 0x00000fff;
	key1data.nnn = rand() & 0x00000fff;

    if(iCardDevice) {	//DSi
		cmdData[7]=0x3D;	// CARD_CMD_ACTIVATE_BF2
    } else {
		cmdData[7]=CARD_CMD_ACTIVATE_BF;
	}

	cmdData[6] = (u8) (key1data.iii >> 4);
	cmdData[5] = (u8) ((key1data.iii << 4) | (key1data.jjj >> 8));
	cmdData[4] = (u8) key1data.jjj;
	cmdData[3] = (u8) (key1data.kkkkk >> 16);
	cmdData[2] = (u8) (key1data.kkkkk >> 8);
	cmdData[1] = (u8) key1data.kkkkk;
	cmdData[0] = (u8) rand();
}

// Note: cmdData must be aligned on a word boundary
static void createEncryptedCommand (u8 command, u8* cmdData, u32 block) {
	unsigned long iii, jjj;

	if (command != CARD_CMD_SECURE_READ)block = key1data.llll;

	if (command == CARD_CMD_ACTIVATE_SEC) {
		iii = key1data.mmm;
		jjj = key1data.nnn;
	} else {
		iii = key1data.iii;
		jjj = key1data.jjj;
	}

	cmdData[7] = (u8) (command | (block >> 12));
	cmdData[6] = (u8) (block >> 4);
	cmdData[5] = (u8) ((block << 4) | (iii >> 8));
	cmdData[4] = (u8) iii;
	cmdData[3] = (u8) (jjj >> 4);
	cmdData[2] = (u8) ((jjj << 4) | (key1data.kkkkk >> 16));
	cmdData[1] = (u8) (key1data.kkkkk >> 8);
	cmdData[0] = (u8) key1data.kkkkk;

	crypt_64bit_up ((u32*)cmdData);

	key1data.kkkkk += 1;
}

static void cardDelay (u16 readTimeout) {
	/* Using a while loop to check the timeout,
	   so we have to wait until one before overflow.
	   This also requires an extra 1 for the timer data.
	   See GBATek for the normal formula used for card timeout.
	*/
	TIMER_DATA(0) = 0 - (((readTimeout & 0x3FFF) + 3));
	TIMER_CR(0)   = TIMER_DIV_256 | TIMER_ENABLE;
	while (TIMER_DATA(0) != 0xFFFF);

	// Clear out the timer registers
	TIMER_CR(0)   = 0;
	TIMER_DATA(0) = 0;
}

static void switchToTwlBlowfish(sNDSHeaderExt* ndsHeader) {
	if (twlBlowfish || ndsHeader->unitCode == 0) return;

	// Used for dumping the DSi arm9i/7i binaries
	u32 portFlagsKey1, portFlagsSecRead;
	int secureBlockNumber;
	int i;
	u8 cmdData[8] __attribute__ ((aligned));
	GameCode* gameCode;

	if (isDSiMode()) { 
		// Reset card slot
		disableSlot1();
		for(int i = 0; i < 25; i++) { swiWaitForVBlank(); }
		enableSlot1();
		for(int i = 0; i < 15; i++) { swiWaitForVBlank(); }

		// Dummy command sent after card reset
		cardParamCommand (CARD_CMD_DUMMY, 0,
			CARD_ACTIVATE | CARD_nRESET | CARD_CLK_SLOW | CARD_BLK_SIZE(1) | CARD_DELAY1(0x1FFF) | CARD_DELAY2(0x3F),
			NULL, 0);
	} else {
		REG_ROMCTRL=0;
		REG_AUXSPICNT=0;
		//ioDelay2(167550);
		for(i = 0; i < 25; i++) { swiWaitForVBlank(); }
		REG_AUXSPICNT=CARD_CR1_ENABLE|CARD_CR1_IRQ;
		REG_ROMCTRL=CARD_nRESET|CARD_SEC_SEED;
		while(REG_ROMCTRL&CARD_BUSY) ;
		cardReset();
		while(REG_ROMCTRL&CARD_BUSY) ;
	}

	//int iCardDevice = 1;

	// Initialise blowfish encryption for KEY1 commands and decrypting the secure area
	gameCode = (GameCode*)ndsHeader->gameCode;
	init_keycode (gameCode->key, 1, 8, 1);

	// Port 40001A4h setting for normal reads (command B7)
	portFlags = ndsHeader->cardControl13 & ~CARD_BLK_SIZE(7);
	// Port 40001A4h setting for KEY1 commands   (usually 001808F8h)
	portFlagsKey1 = CARD_ACTIVATE | CARD_nRESET | (ndsHeader->cardControl13 & (CARD_WR|CARD_CLK_SLOW)) |
		((ndsHeader->cardControlBF & (CARD_CLK_SLOW|CARD_DELAY1(0x1FFF))) + ((ndsHeader->cardControlBF & CARD_DELAY2(0x3F)) >> 16));

	// Adjust card transfer method depending on the most significant bit of the chip ID
	if (!normalChip) {
		portFlagsKey1 |= CARD_SEC_LARGE;
	}

	// 3Ciiijjj xkkkkkxx - Activate KEY1 Encryption Mode
	initKey1Encryption (cmdData, 1);
	cardPolledTransfer((ndsHeader->cardControl13 & (CARD_WR|CARD_nRESET|CARD_CLK_SLOW)) | CARD_ACTIVATE, NULL, 0, cmdData);

	// 4llllmmm nnnkkkkk - Activate KEY2 Encryption Mode
	createEncryptedCommand (CARD_CMD_ACTIVATE_SEC, cmdData, 0);

	if (normalChip) {
		cardPolledTransfer(portFlagsKey1, NULL, 0, cmdData);
		cardDelay(ndsHeader->readTimeout);
	}
	cardPolledTransfer(portFlagsKey1, NULL, 0, cmdData);

	// Set the KEY2 encryption registers
	REG_ROMCTRL = 0;
	REG_CARD_1B0 = cardSeedBytes[ndsHeader->deviceType & 0x07] | (key1data.nnn << 15) | (key1data.mmm << 27) | 0x6000;
	REG_CARD_1B4 = 0x879b9b05;
	REG_CARD_1B8 = key1data.mmm >> 5;
	REG_CARD_1BA = 0x5c;
	REG_ROMCTRL = CARD_nRESET | CARD_SEC_SEED | CARD_SEC_EN | CARD_SEC_DAT;

	// Update the DS card flags to suit KEY2 encryption
	portFlagsKey1 |= CARD_SEC_EN | CARD_SEC_DAT;

	// 1lllliii jjjkkkkk - 2nd Get ROM Chip ID / Get KEY2 Stream
	createEncryptedCommand (CARD_CMD_SECURE_CHIPID, cmdData, 0);

	if (normalChip) {
		cardPolledTransfer(portFlagsKey1, NULL, 0, cmdData);
		cardDelay(ndsHeader->readTimeout);
	}
	cardPolledTransfer(portFlagsKey1 | CARD_BLK_SIZE(7), NULL, 0, cmdData);

	// 2bbbbiii jjjkkkkk - Get Secure Area Block
	portFlagsSecRead = (ndsHeader->cardControlBF & (CARD_CLK_SLOW|CARD_DELAY1(0x1FFF)|CARD_DELAY2(0x3F)))
		| CARD_ACTIVATE | CARD_nRESET | CARD_SEC_EN | CARD_SEC_DAT;

    int secureAreaOffset = 0;
	for (secureBlockNumber = 4; secureBlockNumber < 8; secureBlockNumber++) {
		createEncryptedCommand (CARD_CMD_SECURE_READ, cmdData, secureBlockNumber);

		if (normalChip) {
			cardPolledTransfer(portFlagsSecRead, NULL, 0, cmdData);
			cardDelay(ndsHeader->readTimeout);
			for (i = 8; i > 0; i--) {
				cardPolledTransfer(portFlagsSecRead | CARD_BLK_SIZE(1), secureArea + secureAreaOffset, 0x200, cmdData);
				secureAreaOffset += 0x200/sizeof(u32);
			}
		} else {
			cardPolledTransfer(portFlagsSecRead | CARD_BLK_SIZE(4) | CARD_SEC_LARGE, secureArea + secureAreaOffset, 0x1000, cmdData);
			secureAreaOffset += 0x1000/sizeof(u32);
		}
	}

	// Alllliii jjjkkkkk - Enter Main Data Mode
	createEncryptedCommand (CARD_CMD_DATA_MODE, cmdData, 0);

	if (normalChip) {
		cardPolledTransfer(portFlagsKey1, NULL, 0, cmdData);
		cardDelay(ndsHeader->readTimeout);
    }
	cardPolledTransfer(portFlagsKey1, NULL, 0, cmdData);

	// The 0x800 bytes are modcrypted, so this function isn't ran
	//decryptSecureArea (gameCode->key, secureArea, 1);

	twlBlowfish = true;
}

static u32 cardUnlock(sNDSHeaderExt* ndsHeader);

u32 cardInit (sNDSHeaderExt* ndsHeader) {
	normalChip = false; // As defined by GBAtek, normal chip secure area and header are accessed in blocks of 0x200, other chip in blocks of 0x1000
	nandChip = false;
	nandSection = -1;
	noSlotCrypto = false;
	twlBlowfish = false;

	sysSetCardOwner (BUS_OWNER_ARM9);	// Allow arm9 to access NDS cart
	
	if (isDSiMode()) {
		ResetSlot();
		// Dummy command sent after card reset
		cardParamCommand (CARD_CMD_DUMMY, 0, CARD_ACTIVATE | CARD_nRESET | CARD_CLK_SLOW | CARD_BLK_SIZE(1) | CARD_DELAY1(0x1FFF) | CARD_DELAY2(0x3F), NULL, 0);
		// while(REG_ROMCTRL & CARD_BUSY)swiWaitForVBlank();
	}
	
	/*REG_ROMCTRL = 0;
	REG_AUXSPICNT = 0;
	//ioDelay2(167550);
	for(i = 0; i < 25; i++) { swiWaitForVBlank(); }
	REG_AUXSPICNT = (CARD_CR1_ENABLE | CARD_CR1_IRQ);
	REG_ROMCTRL = (CARD_nRESET | CARD_SEC_SEED);
	while(REG_ROMCTRL & CARD_BUSY)swiWaitForVBlank();
	cardReset();
	while(REG_ROMCTRL & CARD_BUSY)swiWaitForVBlank();*/

	toncset(headerData, 0, 0x1000);
	
	// Read the header
	cardReadHeader((u8*)headerData);
	/*cardParamCommand (CARD_CMD_HEADER_READ, 0, CARD_ACTIVATE | CARD_nRESET | CARD_CLK_SLOW | CARD_BLK_SIZE(1) | CARD_DELAY1(0x1FFF) | CARD_DELAY2(0x3F), (void*)headerData, 0x200/sizeof(u32));
	while(REG_ROMCTRL & CARD_BUSY);*/
	
	tonccpy(ndsHeader, headerData, 0x200);

	
	if ((ndsHeader->unitCode != 0) || (ndsHeader->dsi_flags != 0)) {
		// Extended header found
		if(normalChip) {
			for(int i = 0; i < 8; i++) {
				cardParamCommand (CARD_CMD_HEADER_READ, i * 0x200,
					CARD_ACTIVATE | CARD_nRESET | CARD_CLK_SLOW | CARD_BLK_SIZE(1) | CARD_DELAY1(0x1FFF) | CARD_DELAY2(0x3F),
					headerData + i * 0x200 / sizeof(u32), 0x200/sizeof(u32));
			}
		} else {
			cardParamCommand (CARD_CMD_HEADER_READ, 0,
				CARD_ACTIVATE | CARD_nRESET | CARD_CLK_SLOW | CARD_BLK_SIZE(4) | CARD_DELAY1(0x1FFF) | CARD_DELAY2(0x3F),
				(void*)headerData, 0x1000/sizeof(u32));
		}
		if (ndsHeader->dsi1[0]==0xFFFFFFFF && ndsHeader->dsi1[1]==0xFFFFFFFF
		 && ndsHeader->dsi1[2]==0xFFFFFFFF && ndsHeader->dsi1[3]==0xFFFFFFFF)
		{
			toncset((u8*)headerData+0x200, 0, 0xE00);	// Clear out FFs
		}
		tonccpy(ndsHeader, headerData, sizeof(sNDSHeaderExt));
	}

	// Check header CRC
	if (ndsHeader->headerCRC16 != swiCRC16(0xFFFF, (void*)ndsHeader, 0x15E))return ERR_HEAD_CRC;

	return cardUnlock(ndsHeader);
}

static u32 cardUnlock(sNDSHeaderExt* ndsHeader) {
	u32 portFlagsKey1, portFlagsSecRead;
	int secureBlockNumber;
	int i;
	u8 cmdData[8] __attribute__ ((aligned));
	GameCode* gameCode;

	iCardId = cardReadID(CARD_CLK_SLOW);
	while(REG_ROMCTRL & CARD_BUSY)swiWaitForVBlank();
	*(vu32*)InitialCartChipID = iCardId;
	
	normalChip = (iCardId & BIT(31)) != 0; // ROM chip ID MSB
	nandChip = (iCardId & BIT(27)) != 0; // Card has a NAND chip

	// Initialise blowfish encryption for KEY1 commands and decrypting the secure area
	gameCode = (GameCode*)ndsHeader->gameCode;
	init_keycode (gameCode->key, 2, 8, 0);

	// Port 40001A4h setting for normal reads (command B7)
	portFlags = (ndsHeader->cardControl13 & ~CARD_BLK_SIZE(7));
	// Port 40001A4h setting for KEY1 commands   (usually 001808F8h)
	portFlagsKey1 = (CARD_ACTIVATE | CARD_nRESET | (ndsHeader->cardControl13 & (CARD_WR|CARD_CLK_SLOW)) | ((ndsHeader->cardControlBF & (CARD_CLK_SLOW|CARD_DELAY1(0x1FFF))) + ((ndsHeader->cardControlBF & CARD_DELAY2(0x3F)) >> 16)));

	// Adjust card transfer method depending on the most significant bit of the chip ID
	if (!normalChip)portFlagsKey1 |= CARD_SEC_LARGE;

	// 3Ciiijjj xkkkkkxx - Activate KEY1 Encryption Mode
	initKey1Encryption (cmdData, 0);
	cardPolledTransfer (((ndsHeader->cardControl13 & (CARD_WR|CARD_nRESET|CARD_CLK_SLOW)) | CARD_ACTIVATE), NULL, 0, cmdData);

	// 4llllmmm nnnkkkkk - Activate KEY2 Encryption Mode
	createEncryptedCommand (CARD_CMD_ACTIVATE_SEC, cmdData, 0);

	if (normalChip) {
		cardPolledTransfer(portFlagsKey1, NULL, 0, cmdData);
		cardDelay(ndsHeader->readTimeout);
	}
	cardPolledTransfer(portFlagsKey1, NULL, 0, cmdData);

	// Set the KEY2 encryption registers
	REG_ROMCTRL = 0;
	REG_CARD_1B0 = (cardSeedBytes[ndsHeader->deviceType & 0x07] | (key1data.nnn << 15) | (key1data.mmm << 27) | 0x6000);
	REG_CARD_1B4 = 0x879B9B05;
	REG_CARD_1B8 = (key1data.mmm >> 5);
	REG_CARD_1BA = 0x5c;
	REG_ROMCTRL = (CARD_nRESET | CARD_SEC_SEED | CARD_SEC_EN | CARD_SEC_DAT);

	// Update the DS card flags to suit KEY2 encryption
	portFlagsKey1 |= CARD_SEC_EN | CARD_SEC_DAT;

	// 1lllliii jjjkkkkk - 2nd Get ROM Chip ID / Get KEY2 Stream
	createEncryptedCommand (CARD_CMD_SECURE_CHIPID, cmdData, 0);

	if (normalChip) {
		cardPolledTransfer(portFlagsKey1, NULL, 0, cmdData);
		cardDelay(ndsHeader->readTimeout);
	}
	cardPolledTransfer((portFlagsKey1 | CARD_BLK_SIZE(7)), NULL, 0, cmdData);

	// 2bbbbiii jjjkkkkk - Get Secure Area Block
	portFlagsSecRead = ((ndsHeader->cardControlBF & (CARD_CLK_SLOW|CARD_DELAY1(0x1FFF)|CARD_DELAY2(0x3F))) | CARD_ACTIVATE | CARD_nRESET | CARD_SEC_EN | CARD_SEC_DAT);

    int secureAreaOffset = 0;
	for (secureBlockNumber = 4; secureBlockNumber < 8; secureBlockNumber++) {
		createEncryptedCommand (CARD_CMD_SECURE_READ, cmdData, secureBlockNumber);

		if (normalChip) {
			cardPolledTransfer(portFlagsSecRead, NULL, 0, cmdData);
			cardDelay(ndsHeader->readTimeout);
			for (i = 8; i > 0; i--) {
				cardPolledTransfer((portFlagsSecRead | CARD_BLK_SIZE(1)), (secureArea + secureAreaOffset), 0x200, cmdData);
				secureAreaOffset += 0x200/sizeof(u32);
			}
		} else {
			cardPolledTransfer((portFlagsSecRead | CARD_BLK_SIZE(4) | CARD_SEC_LARGE), (secureArea + secureAreaOffset), 0x1000, cmdData);
			secureAreaOffset += 0x1000/sizeof(u32);
		}
	}

	// Alllliii jjjkkkkk - Enter Main Data Mode
	createEncryptedCommand (CARD_CMD_DATA_MODE, cmdData, 0);

	if (normalChip) {
		cardPolledTransfer(portFlagsKey1, NULL, 0, cmdData);
		cardDelay(ndsHeader->readTimeout);
    }
	cardPolledTransfer(portFlagsKey1, NULL, 0, cmdData);

    //CycloDS doesn't like the dsi secure area being decrypted
    if((ndsHeader->arm9romOffset != 0x4000) || secureArea[0] || secureArea[1])decryptSecureArea (gameCode->key, secureArea, 0);

	if (secureArea[0] == 0x72636E65 /*'encr'*/ && secureArea[1] == 0x6A624F79 /*'yObj'*/) {
		// Secure area exists, so just clear the tag
		secureArea[0] = 0xE7FFDEFF;
		secureArea[1] = 0xE7FFDEFF;
	}

	// Set NAND card section location variables
	if (nandChip) {
		if(ndsHeader->nandRomEnd != 0) {
			// TWL cards (Face Training) multiply by 0x80000 instead of 0x20000
			cardNandRomEnd = ndsHeader->nandRomEnd * (ndsHeader->unitCode == 0 ? 0x20000 : 0x80000);
			cardNandRwStart = ndsHeader->nandRwStart * (ndsHeader->unitCode == 0 ? 0x20000 : 0x80000);
		} else {
			// Jam with the Band (J) (大合奏！バンドブラザーズ) doesn't have the RW section in the header
			cardNandRomEnd = 0x7200000;
			cardNandRwStart = 0x7200000;
		}
	}

	return ERR_NONE;
}

static void WaitFrames(int frames) { for(int i = 0; i < frames; i++)swiWaitForVBlank(); }

static void ReleaseCardArm7() {
	while(fifoCheckValue32(FIFO_USER_04))fifoGetValue32(FIFO_USER_04);
	sysSetCardOwner(BUS_OWNER_ARM7);
	fifoSendValue32(FIFO_USER_03, 1);
	for(int i = 0; i < 60 && !fifoCheckValue32(FIFO_USER_04); i++)swiWaitForVBlank();
	sysSetCardOwner(BUS_OWNER_ARM9);
}

#define R4_PORT 0xA7586000
#define R4_PORT_PLAIN 0xAF184000	// not encrypted

// Command B0 of an R4 until it is ready (4 in the lowest bits). 0 or FFFFFFFF: no answer.
// 5: the answer changes all the time, so the start went wrong
static u32 AskR4(int frames, int silentFrames, u32 port) {
	u32 data = 0xFFFFFFFF, last;
	u16 line = REG_VCOUNT;
	for(int silent = 0; frames > 0 && silent < silentFrames;) {
		last = data;
		data = 0xFFFFFFFF;
		REG_AUXSPICNTH = CARD_CR1_ENABLE | CARD_CR1_IRQ;
		for(int i = 0; i < 8; i++)REG_CARD_COMMAND[i] = i ? 0 : 0xB0;
		REG_ROMCTRL = port;
		while(REG_ROMCTRL & CARD_BUSY) { if(REG_ROMCTRL & CARD_DATA_READY)data = REG_CARD_DATA_RD; }
		if((data == last) && ((data & 7) == 4))break;
		if((data != 0) && (data != 0xFFFFFFFF) && (data != iCardId))silent = 0;
		if(REG_VCOUNT < line) { frames--; silent++; }
		line = REG_VCOUNT;
	}
	return (data == last) ? data : 5;
}

static bool RestartCard(int off, int on) {
	disableSlot1();
	for(int j = 0; j < 120 && (REG_SCFG_MC & 0x0C); j++)swiWaitForVBlank();
	if(REG_SCFG_MC & 0x0C)return false;	// SCFG is locked
	WaitFrames(off);
	enableSlot1();
	for(int j = 0; j < 120 && (REG_SCFG_MC & 0x0C) != 0x08; j++)swiWaitForVBlank();
	WaitFrames(5);
	ReleaseCardArm7();
	REG_ROMCTRL = CARD_nRESET;
	WaitFrames(on);
	return true;
}

// The header which was read last is the one of the r4-dsl.net card. Another R4 may have the same
bool IsR4DSL() {
	sNDSHeaderExt* ndsHeader = (sNDSHeaderExt*)headerData;
	return !memcmp(ndsHeader->gameCode, "ASMA", 4) && (ndsHeader->readTimeout == 0x201E) && (ndsHeader->cardControl13 == 0x00586000);
}

// R4DS.nds needs an R4 which is already running and ready. A silent card is started in a different way with each try.
// The header is read here and not with cardInit, because R4 Upgrade does not always give it a second time. False: the card is not an R4.
// chosen: it should be an R4, so try more. If not chosen, it stops at a header like the one of r4-dsl.net: check IsR4DSL then
bool WakeR4(bool chosen) {
	static const u8 off[5] = { 30, 30, 60, 60, 120 }, on[5] = { 30, 60, 30, 120, 60 };
	const u32 flags = CARD_ACTIVATE | CARD_nRESET | CARD_CLK_SLOW | CARD_BLK_SIZE(1) | CARD_DELAY1(0x1FFF) | CARD_DELAY2(0x3F);
	sysSetCardOwner(BUS_OWNER_ARM9);
	ReleaseCardArm7();
	if(((REG_SCFG_MC & 0x0C) == 0x08) && ((AskR4(30, 30, R4_PORT) & 7) == 4))return true;	// Started by the DSi menu

	for(int i = 0; i < 5; i++) {
		if(!RestartCard(off[i], on[i]))return false;
		if(i == 2) {
			REG_ROMCTRL = 0;
			REG_AUXSPICNT = 0;
			WaitFrames(6);
			REG_AUXSPICNT = CARD_CR1_ENABLE | CARD_CR1_IRQ;
			REG_ROMCTRL = CARD_nRESET | CARD_SEC_SEED;
			WaitFrames(6);
		}
		if(i == 4)cardReadID(CARD_CLK_SLOW);
		else if(i != 1)cardParamCommand(CARD_CMD_DUMMY, 0, flags, NULL, 0);

		for(int j = 0; j < 3; j++) {
			toncset(headerData, 0, 0x200);
			cardParamCommand(CARD_CMD_HEADER_READ, 0, flags, headerData, 0x200/sizeof(u32));
			// CRC of the logo, the one of the header is wrong on some cards
			if(swiCRC16(0xFFFF, (u8*)headerData + 0xC0, 0x9C) == 0xCF56) {
				if(!chosen && IsR4DSL())return false;
				((sNDSHeaderExt*)headerData)->cardControl13 &= ~CARD_WR;
				cardUnlock((sNDSHeaderExt*)headerData);
				const u32 data = AskR4(600, chosen ? 180 : 60, R4_PORT);
				const bool silent = (data == 0) || (data == 0xFFFFFFFF) || (data == iCardId);
				if(!silent && (data & 7) && ((data & 7) <= 4))return true;
				if(silent && !chosen)return false;
				break;
			}
			WaitFrames(15);
		}
	}
	return false;
}

// Unlocks the card of r4-dsl.net: slow clock and a pause after each command
static void UnlockR4DSL(sNDSHeaderExt* ndsHeader, u32 flags) {
	u8 cmdData[8] __attribute__ ((aligned));
	const u16 pause = ndsHeader->readTimeout;
	const u32 read = (ndsHeader->cardControlBF & (CARD_DELAY1(0x1FFF) | CARD_DELAY2(0x3F))) | CARD_CLK_SLOW | CARD_ACTIVATE | CARD_nRESET;
	const u32 key1 = read | CARD_SEC_LARGE | CARD_SEC_EN | CARD_SEC_DAT;

	init_keycode(((GameCode*)ndsHeader->gameCode)->key, 2, 8, 0);
	initKey1Encryption(cmdData, 0);
	cardPolledTransfer(flags & ~CARD_BLK_SIZE(7), NULL, 0, cmdData);
	cardDelay(pause);
	createEncryptedCommand(CARD_CMD_ACTIVATE_SEC, cmdData, 0);
	cardPolledTransfer(read | CARD_SEC_LARGE, NULL, 0, cmdData);
	cardDelay(pause);

	REG_ROMCTRL = 0;
	REG_CARD_1B0 = (cardSeedBytes[ndsHeader->deviceType & 0x07] | (key1data.nnn << 15) | (key1data.mmm << 27) | 0x6000);
	REG_CARD_1B4 = 0x879B9B05;
	REG_CARD_1B8 = (key1data.mmm >> 5);
	REG_CARD_1BA = 0x5c;
	REG_ROMCTRL = (CARD_nRESET | CARD_SEC_SEED | CARD_SEC_EN | CARD_SEC_DAT);

	createEncryptedCommand(CARD_CMD_SECURE_CHIPID, cmdData, 0);
	cardPolledTransfer(key1 | CARD_BLK_SIZE(7), NULL, 0, cmdData);
	cardDelay(pause);
	for(int i = 0; i < 4; i++) {
		createEncryptedCommand(CARD_CMD_SECURE_READ, cmdData, 4 + i);
		cardPolledTransfer(key1 | CARD_BLK_SIZE(4), secureArea + i * 0x400, 0x400, cmdData);
		cardDelay(pause);
	}
	createEncryptedCommand(CARD_CMD_DATA_MODE, cmdData, 0);
	cardPolledTransfer(key1, NULL, 0, cmdData);
	cardDelay(pause);
}

// The same for R4DS_DSL.nds and the card of r4-dsl.net. It stops with the first encrypted command after the start, so WakeR4 can't be used.
// Not chosen: false if the card takes encrypted commands, then it is another R4 with the same header
bool WakeR4DSL(bool chosen) {
	bool checked = chosen;
	const u32 flags = CARD_ACTIVATE | CARD_nRESET | CARD_CLK_SLOW | CARD_BLK_SIZE(1) | CARD_DELAY1(0x1FFF) | CARD_DELAY2(0x3F);
	sysSetCardOwner(BUS_OWNER_ARM9);
	for(int i = 0; i < 4; i++) {
		if(!RestartCard(30, 30))return false;
		cardParamCommand(CARD_CMD_DUMMY, 0, (flags & ~CARD_BLK_SIZE(7)) | CARD_BLK_SIZE(5), NULL, 0);
		cardReadID(CARD_CLK_SLOW);
		toncset(headerData, 0, 0x200);
		cardParamCommand(CARD_CMD_HEADER_READ, 0, flags, headerData, 0x200/sizeof(u32));
		if(swiCRC16(0xFFFF, (u8*)headerData + 0xC0, 0x9C) != 0xCF56)continue;
		cardReadID(CARD_CLK_SLOW);
		iCardId = cardReadID(CARD_CLK_SLOW);
		UnlockR4DSL((sNDSHeaderExt*)headerData, flags);
		WaitFrames(30);
		if((AskR4(480, 60, R4_PORT_PLAIN) & 7) != 4)continue;
		if(checked)return true;
		if((AskR4(30, 30, R4_PORT) & 7) == 4)return false;
		checked = true;	// The card stopped now, start it again
	}
	return false;
}

// If booted from DSi System Menu short cart init with no card reads or pokes to rom ctrl registers can be done.
// System Menu is nice enough to do this for you. :P
// (also is the case for booting from DS Download Play. ;) )
u32 cardInitShort(sNDSHeaderExt* ndsHeader) {
	normalChip = false; // As defined by GBAtek, normal chip secure area and header are accessed in blocks of 0x200, other chip in blocks of 0x1000
	nandChip = false;
	nandSection = -1;
	noSlotCrypto = true;
	
	GameCode* gameCode;

	twlBlowfish = false;

	sysSetCardOwner (BUS_OWNER_ARM9);	// Allow arm9 to access NDS cart
	
	toncset(headerData, 0, 0x1000);
	// tonccpy(headerData, (u32*)0x027FE940, 0x200); // Header of currently inserted cart is preserved here during DS Download Play.
	tonccpy(headerData, (u32*)CartHeaderCopy, 0x180); // Header of currently inserted cart is preserved here from DSi System Menu on DSi consoles.
	
	iCardId = *(u32*)CartChipIDCopy; // This location contains cart's chipID when booting DSiWare that has Slot-1 access.
	// iCardId = *(u32*)0x027FF800; // This location contains cart's chipID for DS Download Play users

	normalChip = ((iCardId & BIT(31)) != 0); // ROM chip ID MSB
	nandChip = ((iCardId & BIT(27)) != 0); // Card has a NAND chip

	tonccpy(ndsHeader, headerData, 0x200);

	// Check header CRC
	if (ndsHeader->headerCRC16 != swiCRC16(0xFFFF, (void*)ndsHeader, 0x15E))return ERR_HEAD_CRC;

	// Initialise blowfish encryption for KEY1 commands and decrypting the secure area
	gameCode = (GameCode*)ndsHeader->gameCode;
	init_keycode (gameCode->key, 2, 8, 0);

	// Port 40001A4h setting for normal reads (command B7)
	portFlags = (ndsHeader->cardControl13 & ~CARD_BLK_SIZE(7));

	if (secureArea[0] == 0x72636E65 /*'encr'*/ && secureArea[1] == 0x6A624F79 /*'yObj'*/) {
		// Secure area exists, so just clear the tag
		secureArea[0] = 0xE7FFDEFF;
		secureArea[1] = 0xE7FFDEFF;
	}

	// Set NAND card section location variables
	if (nandChip) {
		if(ndsHeader->nandRomEnd != 0) {
			// TWL cards (Face Training) multiply by 0x80000 instead of 0x20000
			cardNandRomEnd = (ndsHeader->nandRomEnd * (ndsHeader->unitCode == 0 ? 0x20000 : 0x80000));
			cardNandRwStart = (ndsHeader->nandRwStart * (ndsHeader->unitCode == 0 ? 0x20000 : 0x80000));
		} else {
			// Jam with the Band (J) (大合奏！バンドブラザーズ) doesn't have the RW section in the header
			cardNandRomEnd = 0x7200000;
			cardNandRwStart = 0x7200000;
		}
	}

	return ERR_NONE;
}

u32 cardGetId() { return iCardId; }

void cardRead (u32 src, void* dest, bool nandSave) {
	sNDSHeaderExt* ndsHeader = (sNDSHeaderExt*)headerData;

	if (src >= 0 && src < 0x1000) {
		// Read header
		tonccpy (dest, (u8*)headerData + src, 0x200);
		return;
	} else if (!noSlotCrypto && (src < CARD_SECURE_AREA_OFFSET)) {
		toncset (dest, 0, 0x200);
		return;
	} else if (!noSlotCrypto && (src < CARD_DATA_OFFSET)) {
		// Read data from secure area
		tonccpy (dest, (u8*)secureArea + src - CARD_SECURE_AREA_OFFSET, 0x200);
		return;
	} else if (!noSlotCrypto && (ndsHeader->unitCode != 0) && (src >= ndsHeader->arm9iromOffset) && (src < ndsHeader->arm9iromOffset+CARD_SECURE_AREA_SIZE)) {
		// Read data from secure area
		tonccpy (dest, (u8*)secureArea + src - ndsHeader->arm9iromOffset, 0x200);
		return;
	}

	if (nandChip) {
		if ((src < cardNandRomEnd || !nandSave) && nandSection != -1) {
			cardParamCommand(CARD_CMD_NAND_ROM_MODE, 0, portFlags | CARD_ACTIVATE | CARD_nRESET, NULL, 0);
			nandSection = -1;
		} else if (src >= cardNandRwStart && nandSection != (src - cardNandRwStart) / (128 << 10) && nandSave) {
			if(nandSection != -1) // Need to switch back to ROM mode before switching to another RW section
				cardParamCommand(CARD_CMD_NAND_ROM_MODE, 0, portFlags | CARD_ACTIVATE | CARD_nRESET, NULL, 0);
			cardParamCommand(CARD_CMD_NAND_RW_MODE, src, portFlags | CARD_ACTIVATE | CARD_nRESET, NULL, 0);
			nandSection = (src - cardNandRwStart) / (128 << 10);
		}
	}

	cardParamCommand (CARD_CMD_DATA_READ, src, portFlags | CARD_ACTIVATE | CARD_nRESET | CARD_BLK_SIZE(1), dest, 0x200/sizeof(u32));

	if (!noSlotCrypto && (src > ndsHeader->romSize) && !(nandSave && src >= cardNandRwStart))switchToTwlBlowfish(ndsHeader);
}

void cardReadAlt (u32 src, void* dest, size_t size) {
	sNDSHeaderExt* ndsHeader = (sNDSHeaderExt*)headerData;
	size_t readSize;
	
	if (src >= 0 && src < 0x1000) {
		// Read header
		tonccpy (dest, (u8*)headerData + src, 0x200);
		return;
	} else if ((src < CARD_SECURE_AREA_OFFSET) && !noSlotCrypto) {
		toncset (dest, 0, 0x200);
		return;
	} else if ((src < CARD_DATA_OFFSET) && !noSlotCrypto) {
		// Read data from secure area
		tonccpy (dest, (u8*)secureArea + src - CARD_SECURE_AREA_OFFSET, 0x200);
		return;
	} else if ((ndsHeader->unitCode != 0) && (src >= ndsHeader->arm9iromOffset) && (src < ndsHeader->arm9iromOffset+CARD_SECURE_AREA_SIZE)) {
		// Read data from secure area
		tonccpy (dest, (u8*)secureArea + src - ndsHeader->arm9iromOffset, 0x200);
		return;
	}

	if ((src > ndsHeader->romSize) && !noSlotCrypto)switchToTwlBlowfish(ndsHeader);

	while (size > 0) {
		readSize = size < CARD_DATA_BLOCK_SIZE ? size : CARD_DATA_BLOCK_SIZE;
		cardParamCommand (CARD_CMD_DATA_READ, src, (portFlags &~CARD_BLK_SIZE(7)) | CARD_ACTIVATE | CARD_nRESET | CARD_BLK_SIZE(1), dest, readSize);
		src += readSize;
		dest += readSize/sizeof(*dest);
		size -= readSize;
	}
}

// src must be a 0x800 byte array
void cardWriteNand (void* src, u32 dest) {
	if (dest < cardNandRwStart || !nandChip)return;

	if (nandSection != (dest - cardNandRwStart) / (128 << 10)) {
		if(nandSection != -1) // Need to switch back to ROM mode before switching to another RW section
			cardParamCommand(CARD_CMD_NAND_ROM_MODE, 0, portFlags | CARD_ACTIVATE | CARD_nRESET, NULL, 0);
		cardParamCommand(CARD_CMD_NAND_RW_MODE, dest, portFlags | CARD_ACTIVATE | CARD_nRESET, NULL, 0);
		nandSection = (dest - cardNandRwStart) / (128 << 10);
	}

	cardParamCommand(CARD_CMD_NAND_WRITE_ENABLE, 0, portFlags | CARD_ACTIVATE | CARD_nRESET, NULL, 0);

	const u8 cmdData[8] = {0, 0, 0, dest, dest >> 8, dest >> 16, dest >> 24, CARD_CMD_NAND_WRITE_BUFFER};
	for (int i = 0; i < 4; i++) {
		cardPolledTransferWrite(portFlags | CARD_ACTIVATE | CARD_WR | CARD_nRESET | CARD_BLK_SIZE(1), src + (i * 0x200), 0x200 / sizeof(u32), cmdData);
	}

	cardParamCommand(CARD_CMD_NAND_COMMIT_BUFFER, 0, portFlags | CARD_ACTIVATE | CARD_nRESET, NULL, 0);

	u32 status;
	do {
		cardParamCommand(CARD_CMD_NAND_READ_STATUS, 0, portFlags | CARD_ACTIVATE | CARD_nRESET | CARD_BLK_SIZE(7), &status, 1);
	} while((status & BIT(5)) == 0);

	cardParamCommand(CARD_CMD_NAND_DISCARD_BUFFER, 0, portFlags | CARD_ACTIVATE | CARD_nRESET, NULL, 0);
}
