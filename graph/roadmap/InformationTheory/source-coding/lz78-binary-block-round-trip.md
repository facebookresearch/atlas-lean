# Binary LZ78 block decoding inverts encoding

Fix a finite alphabet $A$ of size $\alpha\ge 2$, a bijection $I:A\to\{0,\ldots,\alpha-1\}$, and an integer $n\ge 1$. Let $E$ be the binary LZ78 block encoder for $A$ and $I$, and let $D_n$ be the corresponding binary decoder with known block length $n$. For every word $x$ of length $n$ over $A$, $D_n(E(x))$ is defined and equals $x$.

## Depends on

- [Binary serialization of LZ78 block tokens](lz78-binary-block-encoding.md)
- [Binary LZ78 decoding with a known block length](lz78-binary-block-decoding.md)

## Proof depends on

- [LZ78 incremental parsing](../../ComputerScience/not-yet-classified/lz78/parse.md)
- [LZ78 phrases are nonempty](../../ComputerScience/not-yet-classified/lz78/ne-nil-of-mem-parse.md)

## Sources

- J. Ziv and A. Lempel, "Compression of individual sequences via variable-rate coding," IEEE Transactions on Information Theory 24(5) (1978), 530–536, Section II, proof of Theorem 2, unique decipherability and decoding steps (i)–(iii), p. 533.
