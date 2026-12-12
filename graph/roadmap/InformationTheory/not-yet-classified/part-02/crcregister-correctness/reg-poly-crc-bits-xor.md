# Reg Poly crc Bits xor

`n` steps after XORing an `n`-bit word `y` into the register `c` give `(X ^ n * regPoly r c + X ^ r * regPoly n y) % (X ^ r + regPoly r P)`, when the generator and starting value are below `2^r` and `y < 2 ^ n`: the word enters least
significant bit first.
