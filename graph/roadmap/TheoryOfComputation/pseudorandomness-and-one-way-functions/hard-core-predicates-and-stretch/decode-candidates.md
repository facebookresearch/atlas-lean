# Decoding the output bitstring into candidate codewords

Split the output bitstring
into consecutive blocks of `n` bits, dropping a trailing partial block, and read each block
as one `n`-bit string. For `n = 0` there is a single empty word, which is returned.
