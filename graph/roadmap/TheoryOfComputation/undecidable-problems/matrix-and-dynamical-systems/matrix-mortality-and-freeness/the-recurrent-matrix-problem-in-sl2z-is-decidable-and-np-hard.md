# The recurrent matrix problem in SL(2, Z) is decidable and NP-hard

For finitely many integer $2 \times 2$ matrices of determinant $1$ and a matrix $M$ in the semigroup they generate, it is decidable whether $M$ is a product of generators in infinitely many ways, and this problem is NP-hard.

**Theorem (Ko and Potapov).** Let $G$ be a finite set of integer $2 \times 2$ matrices of determinant $1$ and $S = \langle G \rangle$. The [recurrent matrix problem](the-recurrent-matrix-problem-is-undecidable-for-4x4-integer-matrices.md) for $G$, which asks, given $M \in S$, whether $M$ has infinitely many factorizations over $G$, is [decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) and [NP-hard](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/nphard.md) (Theorem 15 of the source).

## Depends on

- [The recurrent matrix problem is undecidable for 4×4 integer matrices](the-recurrent-matrix-problem-is-undecidable-for-4x4-integer-matrices.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [NP-hardness](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/nphard.md)

## Proof depends on

- [Unique factorization in semigroups of SL(2, Z) is decidable and NP-hard](unique-factorization-in-sl2z-is-decidable-and-np-hard.md)

## Expansion

This page becomes ready once [unique factorization in SL(2, Z)](unique-factorization-in-sl2z-is-decidable-and-np-hard.md) is: with the languages of the proof of Theorem 12 of the source, $M$ has infinitely many factorizations exactly when the context-free language $L_M \cap L_S$ is infinite (proof of Lemma 16), and finiteness of a context-free language is decidable; the encoding of the subset sum problem in that proof gives NP-hardness as well. It also needs a page for the decidability of finiteness of context-free languages.

## Sources

- Sang-Ki Ko and I. Potapov, "Matrix Semigroup Freeness Problems in SL(2, ℤ)", in *SOFSEM 2017: Theory and Practice of Computer Science*, Lecture Notes in Computer Science 10139, Springer, 2017, pp. 268–279, doi:[10.1007/978-3-319-51963-0_21](https://doi.org/10.1007/978-3-319-51963-0_21); read as arXiv:1610.09834v1, whose numbering is used here: Theorem 15 with its proof, Proposition 14, Theorem 12 and the proof of Lemma 16.
