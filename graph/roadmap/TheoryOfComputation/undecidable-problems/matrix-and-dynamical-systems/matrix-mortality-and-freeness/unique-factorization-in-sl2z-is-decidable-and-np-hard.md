# Unique factorization in semigroups of SL(2, Z) is decidable and NP-hard

For finitely many integer $2 \times 2$ matrices of determinant $1$ and a matrix $M$ in the semigroup they generate, it is decidable whether $M$ is a product of generators in more than one way, and this problem is NP-hard.

**Theorem (Ko and Potapov).** Let $G = \{M_1, \dots, M_n\}$ be a finite set of integer $2 \times 2$ matrices of determinant $1$ and $S = \langle G \rangle$ the semigroup they generate. With factorizations over $G$ as in [the $4 \times 4$ case](unique-factorization-is-undecidable-for-4x4-integer-matrices.md), there is an algorithm that [decides](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), given $G$ and $M \in S$, whether $M$ has more than one factorization over $G$, and this problem is [NP-hard](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/nphard.md) (Theorem 12 of the source).

## Depends on

- [Unique factorization in semigroups of 4×4 integer matrices is undecidable](unique-factorization-is-undecidable-for-4x4-integer-matrices.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [NP-hardness](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/nphard.md)

## Expansion

This page becomes ready once the results its proof uses have pages. Decidability rests on the representation of each matrix of $\mathrm{SL}(2, \mathbb{Z})$, up to sign, by a unique reduced word over the generators $s$ and $r$ (Theorem 7 of the source, after Lyndon and Schupp). From it, the words over $\{s, r\}$ representing a given matrix form a context-free language $L_M$ (Lemma 8). Intersected with the regular language $L_S = \{w_1, \dots, w_n\}^+$ of encoded products of generators, $L_M \cap L_S$ holds one word for each representation of $M$, and the factorizations are counted along the accepting paths of an automaton for $L_S$. NP-hardness rests on the encoding of the subset sum problem used for Theorem 11 of the source; its full proof is in the appendix of the arXiv version.

## Sources

- Sang-Ki Ko and I. Potapov, "Matrix Semigroup Freeness Problems in SL(2, ℤ)", in *SOFSEM 2017: Theory and Practice of Computer Science*, Lecture Notes in Computer Science 10139, Springer, 2017, pp. 268–279, doi:[10.1007/978-3-319-51963-0_21](https://doi.org/10.1007/978-3-319-51963-0_21); read as arXiv:1610.09834v1, whose numbering is used here: Theorem 7, Lemma 8, Theorem 11 and Theorem 12 with its proof.
