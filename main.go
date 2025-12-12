package main

import (
	"crypto/rand"
	"fmt"
	"math/bits"
	"sort"
)

/* -----------------------------------------------------
   S-box / P-box
----------------------------------------------------- */

var (
	S = [16]uint8{
		0xC, 0x5, 0x6, 0xB,
		0x9, 0x0, 0xA, 0xD,
		0x3, 0xE, 0xF, 0x8,
		0x4, 0x7, 0x1, 0x2,
	}

	InvS [16]uint8

	SDes = [16]uint8{
		0xE, 0x4, 0xD, 0x1,
		0x2, 0xF, 0xB, 0x8,
		0x3, 0xA, 0x6, 0xC,
		0x5, 0x9, 0x0, 0x7,
	}

	InvSDes [16]uint8

	P = [16]uint8{
		0x0, 0x4, 0x8, 0xC,
		0x1, 0x5, 0x9, 0xD,
		0x2, 0x6, 0xA, 0xE,
		0x3, 0x7, 0xB, 0xF,
	}

	InvP [16]uint8

	rounds = 4
)

/* -----------------------------------------------------
   Utility
----------------------------------------------------- */

func prepareInverses() {
	for i := 0; i < 16; i++ {
		InvS[S[i]] = uint8(i)
		InvP[P[i]] = uint8(i)
		InvSDes[SDes[i]] = uint8(i)
	}
}

/* -----------------------------------------------------
   SPN Components
----------------------------------------------------- */

func SubBytes(x uint16, s [16]uint8) uint16 {
	return (uint16(s[(x>>12)&0xF]) << 12) |
		(uint16(s[(x>>8)&0xF]) << 8) |
		(uint16(s[(x>>4)&0xF]) << 4) |
		uint16(s[x&0xF])
}

func muteBits(x uint16, p [16]uint8) uint16 {
	var r uint16 = 0
	for i := 0; i < 16; i++ {
		b := (x >> i) & 1
		r |= b << p[i]
	}
	return r
}

/* -----------------------------------------------------
   SPN Encrypt/Decrypt
----------------------------------------------------- */

func EncryptBlock(x uint16, keys []uint16) uint16 {
	for r := 0; r < rounds-1; r++ {
		x ^= keys[r]
		x = SubBytes(x, S)
		x = muteBits(x, P)
	}
	x ^= keys[rounds-1]
	x = SubBytes(x, S)
	x ^= keys[rounds]
	return x
}

func DecryptBlock(x uint16, keys []uint16) uint16 {
	x ^= keys[rounds]
	x = SubBytes(x, InvS)
	x ^= keys[rounds-1]

	for r := rounds - 2; r >= 0; r-- {
		x = muteBits(x, InvP)
		x = SubBytes(x, InvS)
		x ^= keys[r]
	}
	return x
}

func EncryptSPN(arr []uint16, keys []uint16) []uint16 {
	out := make([]uint16, len(arr))
	for i := range arr {
		out[i] = EncryptBlock(arr[i], keys)
	}
	return out
}

/* -----------------------------------------------------
   Key schedule
----------------------------------------------------- */

func GenerateKeys16(rounds int) ([]uint16, error) {
	var kb [2]byte
	_, err := rand.Read(kb[:])
	if err != nil {
		return nil, err
	}
	k := uint16(kb[0])<<8 | uint16(kb[1])

	keys := make([]uint16, rounds+1)
	for i := 0; i < rounds+1; i++ {
		keys[i] = k
		k = bits.RotateLeft16(k, 4)
	}
	return keys, nil
}

/* -----------------------------------------------------
   Hels for DDT / chosen pairs
----------------------------------------------------- */

func makeDDT(sbox [16]uint8) [16][16]int {
	var ddt [16][16]int
	for deltaX := 0; deltaX < 16; deltaX++ {
		for x1 := 0; x1 < 16; x1++ {
			x2 := x1 ^ deltaX
			deltaY := sbox[x1] ^ sbox[x2]
			ddt[deltaX][deltaY]++
		}
	}
	return ddt
}

func printTableInt(table [16][16]int, title string) {
	fmt.Println(title)
	for i := 0; i < 16; i++ {
		for j := 0; j < 16; j++ {
			fmt.Printf("%4d", table[i][j])
		}
		fmt.Println()
	}
}

// generateChosenPairs: возвращает PT и CT длины 2N:
// PT[0..N-1] = x1, PT[N..2N-1] = x2
func generateChosenPairs(N int, deltaP uint16, keys []uint16) ([]uint16, []uint16) {
	PT := make([]uint16, 2*N)
	CT := make([]uint16, 2*N)

	for i := 0; i < N; i++ {
		var buff [2]byte
		_, err := rand.Read(buff[:])
		if err != nil {
			return nil, nil
		}

		x1 := uint16(buff[0])<<8 | uint16(buff[1])
		x2 := x1 ^ deltaP

		y1 := EncryptBlock(x1, keys)
		y2 := EncryptBlock(x2, keys)

		PT[i] = x1
		PT[i+N] = x2

		CT[i] = y1
		CT[i+N] = y2
	}

	return PT, CT
}

/* -----------------------------------------------------
   Differential attack implementation
   (Хейса: активны S-boxes S42 (nibble #2) и S44 (nibble #0))
----------------------------------------------------- */

// partialDecryptLastRound: для candidate guess (8 bit) возвращает U inputs
// guess: high 4 bits = nibble2 (bits 8..11), low 4 bits = nibble0 (bits 0..3)
func partialDecryptLastRound(C uint16, guess uint8) (u2, u4 uint8) {
	var k uint16
	k |= uint16((guess>>4)&0xF) << 8 // nibble #2 -> bits 8..11
	k |= uint16(guess&0xF) << 0      // nibble #0 -> bits 0..3

	tmp := C ^ k

	v4 := uint8(tmp & 0xF)
	v2 := uint8((tmp >> 8) & 0xF)

	u4 = InvS[v4]
	u2 = InvS[v2]
	return
}

// isRightDelta: проверяет что (∆U4 nibble2 == 6) и (∆U4 nibble0 == 6)
func isRightDelta(u2a, u4a, u2b, u4b uint8) bool {
	return (u2a^u2b) == 0x6 && (u4a^u4b) == 0x6
}

// DifferentialAttack: выполняет атаку по N выбранным парам
// PT,CT длины 2N (пары расположены парами как в generateChosenPairs)
func DifferentialAttack(PT, CT []uint16) (uint8, []int) {
	N := len(PT) / 2
	counts := make([]int, 256)

	for pair := 0; pair < N; pair++ {
		C1 := CT[pair]
		C2 := CT[pair+N]

		// фильтр по выходу: S41 (nibble#3) и S43 (nibble#1) должны иметь нулевую разность
		dC := C1 ^ C2
		if ((dC>>12)&0xF) != 0 || ((dC>>4)&0xF) != 0 {
			continue
		}

		// для каждого кандидата частичного ключа
		for g := 0; g < 256; g++ {
			u2a, u4a := partialDecryptLastRound(C1, uint8(g))
			u2b, u4b := partialDecryptLastRound(C2, uint8(g))

			if isRightDelta(u2a, u4a, u2b, u4b) {
				counts[g]++
			}
		}
	}

	// находим макс
	best := 0
	bestCount := -1
	for g := 0; g < 256; g++ {
		if counts[g] > bestCount {
			bestCount = counts[g]
			best = g
		}
	}

	return uint8(best), counts
}

/* -----------------------------------------------------
   Full key recovery: интерпретация partial candidates
   partial candidate 'p' : high nibble = nibble2, low nibble = nibble0
   поэтому перебираме неизвестные nibble3 и nibble1
----------------------------------------------------- */

func RecoverFullKey(PT, CT []uint16, partial []int) []uint16 {
	N := len(PT)
	var found []uint16
	checkPairs := 30

	if N < checkPairs {
		checkPairs = N
	}

	for _, p := range partial {
		n2 := uint16((p >> 4) & 0xF)
		n4 := uint16(p & 0xF)

		for n1 := 0; n1 < 16; n1++ {
			for n3 := 0; n3 < 16; n3++ {
				k := uint16(n1)<<12 | uint16(n2)<<8 | uint16(n3)<<4 | uint16(n4)

				keys := make([]uint16, rounds+1)
				cur := k
				for i := range keys {
					keys[i] = cur
					cur = bits.RotateLeft16(cur, 4)
				}

				ok := true
				for i := 0; i < checkPairs; i++ {
					if DecryptBlock(CT[i], keys) != PT[i] {
						ok = false
						break
					}
				}
				if ok {
					found = append(found, k)
				}
			}
		}
	}

	return found
}

/* -----------------------------------------------------
   Hel: top K candidates
----------------------------------------------------- */

type pairCnt struct {
	g, c int
}

func topK(counts []int, K int) []pairCnt {
	arr := make([]pairCnt, 256)
	for g := 0; g < 256; g++ {
		arr[g] = pairCnt{g, counts[g]}
	}
	sort.Slice(arr, func(i, j int) bool {
		return arr[i].c > arr[j].c
	})
	if K > len(arr) {
		K = len(arr)
	}
	return arr[:K]
}

func extractTopGuesses(top []pairCnt) []int {
	pars := make([]int, 0, len(top))
	for _, t := range top {
		pars = append(pars, t.g)
	}
	return pars
}

/* -----------------------------------------------------
   Text hels (demo)
----------------------------------------------------- */

func TextToBlocks(text string) []uint16 {
	b := []byte(text)
	if len(b)%2 != 0 {
		b = append(b, 0)
	}
	blocks := make([]uint16, len(b)/2)
	for i := 0; i < len(b)/2; i++ {
		blocks[i] = uint16(b[2*i])<<8 | uint16(b[2*i+1])
	}
	return blocks
}

func BlocksToText(blocks []uint16) string {
	b := make([]byte, len(blocks)*2)
	for i, bl := range blocks {
		b[2*i] = byte(bl >> 8)
		b[2*i+1] = byte(bl & 0xFF)
	}
	// trim trailing zeros
	for len(b) > 0 && b[len(b)-1] == 0 {
		b = b[:len(b)-1]
	}
	return string(b)
}

/* -----------------------------------------------------
   MAIN
----------------------------------------------------- */

func main() {
	ddt := makeDDT(S)
	printTableInt(ddt, "DDT:")

	prepareInverses()

	// Сгенерируем реальные ключи (тот же ключ используется по кругу)
	keys, err := GenerateKeys16(rounds)
	if err != nil {
		panic(err)
	}
	fmt.Printf("\nREAL last key = 0x%04X\n", keys[rounds])

	// Параметры атаки
	Npairs := 5000
	deltaP := uint16(0x0B00) // [0000 1011 0000 0000] как в статье Хейса

	PT, CT := generateChosenPairs(Npairs, deltaP, keys)

	// Запуск дифференциальной атаки
	bestGuess, counts := DifferentialAttack(PT, CT)
	fmt.Printf("\nBest single guess (by max count) = 0x%02X (count=%d)\n", bestGuess, counts[bestGuess])

	// Выведем top 10 кандидатов
	top := topK(counts, 10)
	fmt.Println("\nTop 10 partial-key candidates (guess : count):")
	for _, t := range top {
		fmt.Printf("0x%02X : %d\n", t.g, t.c)
	}

	// Попытка восстановить полный ключ, проверяя top candidates
	pars := extractTopGuesses(top)
	found := RecoverFullKey(PT, CT, pars)
	fmt.Println("\nRecovered full keys (candidate master keys):")
	for _, k := range found {
		fmt.Printf("0x%04X\n", k)
	}

	// Демонстрация расшифровки зашифрованного сообщения (как в предыдущей лабе)
	secret := "Secret text for demo"
	testPT := TextToBlocks(secret)
	testCT := EncryptSPN(testPT, keys)

	if len(found) > 0 {
		// берем первый найденный
		foundKey := found[0]
		keysRecovered := make([]uint16, rounds+1)
		cur := foundKey
		for i := range keysRecovered {
			keysRecovered[i] = cur
			cur = bits.RotateLeft16(cur, 4)
		}

		decrypted := make([]uint16, len(testCT))
		for i := range testCT {
			decrypted[i] = DecryptBlock(testCT[i], keysRecovered)
		}

		decryptedText := BlocksToText(decrypted)
		fmt.Printf("\nTest PT = %q\n", secret)
		fmt.Printf("Encrypted blocks = %v\n", testCT)
		fmt.Printf("Decrypted text (with recovered key) = %q\n", decryptedText)
	} else {
		fmt.Println("\nNo full key recovered from top candidates; cannot demo decryption.")
	}
}
