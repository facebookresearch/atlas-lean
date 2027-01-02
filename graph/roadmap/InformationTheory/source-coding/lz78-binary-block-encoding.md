# Binary serialization of LZ78 block tokens

Fix a finite alphabet $A$ of size $\alpha\ge 2$ and a bijection $I:A\to\{0,\ldots,\alpha-1\}$. For a nonempty finite word $x$ over $A$, take its LZ78 phrases $w_1,\ldots,w_m$ with the terminal-suffix convention, and let $w_0$ be the empty word. For $1\le j\le m$, let $(r_j,a_j)$ be the extension pair determined by $0\le r_j<j$, $a_j\in A$, and $w_j=w_{r_j}a_j$, where juxtaposition denotes concatenation. This binary variant uses the extension pair even for a repeated final phrase, unlike the [LZ78 encoding](lz78/encode.md), which sends the index of the repeated phrase with `none`. Define $E(x)$ by concatenating, in increasing order of $j$, the binary representations of $\alpha r_j+I(a_j)$, most significant bit first and padded on the left with zeros to exactly $\lceil\log_2(j\alpha)\rceil$ bits each.

## Depends on

- [LZ78 incremental parsing](lz78/parse.md)
- [LZ78 encoding](lz78/encode.md)
- [Proper prefixes of an LZ78 phrase are earlier phrases](lz78/prefix-mem-parse.md)
- [LZ78 phrases are nonempty](lz78/ne-nil-of-mem-parse.md)
- [Only the final LZ78 phrase can repeat](lz78-terminal-phrase-repetition.md)

## Proof depends on

None.

## Sources

- J. Ziv and A. Lempel, "Compression of individual sequences via variable-rate coding," IEEE Transactions on Information Theory 24(5) (1978), 530–536, Section II, proof of Theorem 2, phrase indices and their binary representations following (12), p. 533.
