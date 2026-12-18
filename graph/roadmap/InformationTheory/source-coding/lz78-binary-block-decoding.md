# Binary LZ78 decoding with a known block length

Fix a finite alphabet $A$ of size $\alpha\ge 2$, a bijection $I:A\to\{0,\ldots,\alpha-1\}$, and an integer $n\ge 1$. Define a partial decoder $D_n$ from finite bit strings to words of length $n$ over $A$. Start with empty output and store the empty word at index $0$. For successive integers $j\ge 1$, while the output has length less than $n$, read the next field of the encoder's width $\lceil\log_2(j\alpha)\rceil$ bits as an integer $q$ with the most significant bit first. Write $q=\alpha r+b$ with integers $r\ge 0$ and $0\le b<\alpha$. The decoder is undefined if there are too few bits for the field or if $r\ge j$. Otherwise append $I^{-1}(b)$ to the word stored at index $r$, store the resulting word at index $j$, and append it to the output. As soon as the output has at least $n$ symbols, return its first $n$ symbols without reading any remaining bits.

## Depends on

- [Binary serialization of LZ78 block tokens](lz78-binary-block-encoding.md)

## Proof depends on

None.

## Sources

- J. Ziv and A. Lempel, "Compression of individual sequences via variable-rate coding," IEEE Transactions on Information Theory 24(5) (1978), 530–536, Section II, proof of Theorem 2, decoding steps (i)–(iii), p. 533.
