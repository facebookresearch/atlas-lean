# Coordinate wave for distinct rapidities

For an integer $N\ge1$, $L,c>0$ and pairwise distinct real numbers $k_1,\ldots,k_N$, define the Bethe wave in the chamber $0<x_1<\cdots<x_N<L$ by

$$
\psi_k(x)=\sum_{\sigma\in S_N}\operatorname{sgn}(\sigma)
\prod_{1\le a<b\le N}(k_{\sigma(a)}-k_{\sigma(b)}+ic)
\exp\!\left(i\sum_{j=1}^N k_{\sigma(j)}x_j\right).
$$

Here $i^2=-1$, $S_N$ is the permutation group and the sign is its parity character. Use the empty product $1$ for $N=1$. Extend by symmetry to the other chambers and by the ordered formula to their boundaries. No normalization is imposed.

## Depends on

- [Sign of a permutation of a finite set](../../../../GroupTheory/permutation-groups/symmetric-groups/sign-of-a-permutation/sign-of-a-permutation.md)

## Sources

- M. Takahashi, [*Thermodynamical Bethe Ansatz and Condensed Matter*](https://arxiv.org/pdf/cond-mat/9708087v1), lecture notes, arXiv:cond-mat/9708087v1 (1997), part 2, §1, (2), with prefactor one.
- Z. Ristivojevic, [*The Lieb–Liniger model*](https://arxiv.org/pdf/2604.24784v1), J. Phys. A 59 (2026), 373001, arXiv:2604.24784v1, §2.2, (2.2), up to an overall factor.
