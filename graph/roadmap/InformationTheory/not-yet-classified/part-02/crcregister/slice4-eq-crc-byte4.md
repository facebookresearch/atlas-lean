# Slice-by-4

For a 32-bit register `c`, four lookups in the tables
`T k i = crcBits P (8 * (k + 1)) i`, indexed by the octets XOR the register's octets, give four
byte steps.
