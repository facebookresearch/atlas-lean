# Word length in adjacent transpositions equals inversion number

For every $n \ge 2$ and every permutation $\pi \in S_n$, the word length $\ell_{S_{\mathrm{adj}}}(\pi)$ in the adjacent-transposition generating set $S_{\mathrm{adj}} = \{(1\,2), \dots, (n-1\,n)\}$ equals the inversion number $\mathrm{inv}(\pi)$.

Let $n \ge 2$ and let $S_{\mathrm{adj}} = \{s_1, \dots, s_{n-1}\} \subseteq S_n$ be the symmetric generating set of adjacent transpositions $s_i = (i\ i+1)$ ($1 \le i \le n - 1$). Then for every $\pi \in S_n$, the Coxeter word length $\ell_{S_{\mathrm{adj}}}(\pi) = d_{S_{\mathrm{adj}}}(\mathrm{id}, \pi)$ (the minimum number of factors in an expression of $\pi$ as a product of elements of $S_{\mathrm{adj}}$) equals its inversion number:

$$\ell_{S_{\mathrm{adj}}}(\pi) = \mathrm{inv}(\pi).$$

## Depends on

- [Number of inversions of a permutation](../../../Combinatorics/permutations/permutation-statistics/classical-permutation-statistics/perm-inversion-count.md)
- [Word distance of a finite subset of a group](../../../Geometry/geometric-group-theory/actions-and-coarse-geometry/hilbert-space-compression/word-dist.md)

## Proof depends on

- [Number of inversions of a permutation](../../../Combinatorics/permutations/permutation-statistics/classical-permutation-statistics/perm-inversion-count.md)
- [Word distance of a finite subset of a group](../../../Geometry/geometric-group-theory/actions-and-coarse-geometry/hilbert-space-compression/word-dist.md)

## Sources

- A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics 231, Springer (2005), Proposition 1.5.2, [DOI: 10.1007/3-540-27596-7](https://doi.org/10.1007/3-540-27596-7).
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press (2012), Section 1.3, [DOI: 10.1017/cbo9781139058520](https://doi.org/10.1017/cbo9781139058520).
