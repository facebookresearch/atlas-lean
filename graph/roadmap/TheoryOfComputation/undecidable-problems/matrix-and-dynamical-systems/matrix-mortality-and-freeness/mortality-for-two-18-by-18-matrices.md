# Mortality is undecidable for two 18 × 18 integer matrices

Given a set $E$ of exactly two $18\times 18$ integer matrices, no algorithm decides whether some nonempty product of matrices from $E$ is the zero matrix. The factors may repeat in any order. Only the matrix entries vary, not the dimension or the number of generators.

## Proof sketch

The reduction of Cassaigne and Karhumäki trades generators for dimension: undecidability for $k$ matrices of size $d\times d$ gives undecidability for two matrices of size $kd\times kd$. Neary applies it with $k=6$ and $d=3$, giving dimension $18$. The [earlier dimension bound of 21](mortality-and-freeness-bounds-from-claus.md) came from seven generators in dimension three.

## Depends on

- [The matrix mortality problem](the-matrix-mortality-problem.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Mortality is undecidable for six 3 × 3 integer matrices](mortality-for-six-3-by-3-matrices.md)
- [Trading generators for dimension in matrix mortality](two-generator-mortality-reduction.md)

## Sources

- T. Neary, [“Undecidability in Binary Tag Systems and the Post Correspondence Problem for Five Pairs of Words”](https://doi.org/10.4230/LIPIcs.STACS.2015.649), *STACS 2015*, LIPIcs 30, pp. 649–661: §1, p. 650, and §4, Corollary 12 and the preceding sentence, p. 660.
- V. Halava, T. Harju and M. Hirvensalo, [“Undecidability Bounds for Integer Matrices Using Claus Instances”](https://doi.org/10.1142/S0129054107005066), *International Journal of Foundations of Computer Science* 18 (2007), pp. 931–948: §4, the paragraph immediately before Theorem 11 and Theorem 11 in the [authors' copy](https://users.utu.fi/harju/articles/HHH_ClausInst.pdf).
