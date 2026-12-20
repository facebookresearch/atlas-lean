# Short-seed matrix verification

To check three $n$-by-$n$ binary matrices, take a
field of size $2^s$ with $s=\lceil\log_2(16n)\rceil$ and a binary linear encoding of its
elements. Use two independent uniform field elements $a,b$ to generate seed coordinate $j$
by taking the binary inner product of the encodings of $a^j$ and $b$. A correct product always
passes; for an incorrect product, at most $17/32$ of the field pairs pass. After the seed is
formed, the matrix checks use $3n^2$ additions and $3n^2$ multiplications in the binary field.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, §6.6, Exercise 6.25(b), p. 166, using §6.3, Theorem 6.30, p. 153. The exercise asks for error at most $2/3$. The stronger count and the separate matrix-phase accounting use the zero-based field-power sampler.
