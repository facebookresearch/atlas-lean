# Unique factorization in semigroups of 4×4 integer matrices is undecidable

No algorithm decides, given finitely many $4 \times 4$ integer matrices and a matrix $M$ in the semigroup they generate, whether $M$ can be written as a product of generators in more than one way.

**Theorem (Ko and Potapov).** Let $G = \{M_1, \dots, M_n\} \subseteq \mathbb{Z}^{4 \times 4}$ be a finite set of matrices and $S = \langle G \rangle$ the semigroup they generate under matrix multiplication. A *factorization* of $M \in S$ over $G$ is a finite nonempty sequence $(i_1, \dots, i_k)$ of indices with $M = M_{i_1} M_{i_2} \cdots M_{i_k}$. There is no algorithm that [decides](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), given $G$ and a matrix $M \in S$, whether $M$ has more than one factorization over $G$ (Theorem 13 of the source).

The proof reduces from the fixed element Post correspondence problem restricted to instances in which no nonempty product of pairs reduces to $(\varepsilon, \varepsilon)$.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The fixed element Post correspondence problem is undecidable](../../post-correspondence-problem/the-fixed-element-post-correspondence-problem-is-undecidable.md)
- [A free subgroup of rank two in SL(2, Z)](../../../../Geometry/geometric-group-theory/ping-pong-and-free-subgroups/free-subgroup-of-sl2z.md)

## Sources

- Sang-Ki Ko and I. Potapov, "Matrix Semigroup Freeness Problems in SL(2, ℤ)", in *SOFSEM 2017: Theory and Practice of Computer Science*, Lecture Notes in Computer Science 10139, Springer, 2017, pp. 268–279, doi:[10.1007/978-3-319-51963-0_21](https://doi.org/10.1007/978-3-319-51963-0_21); read as arXiv:1610.09834v1, whose numbering is used here: Theorem 13 with its proof (reduction from the fixed element Post correspondence problem) and Lemma 5.
- P. C. Bell and I. Potapov, "Periodic and infinite traces in matrix semigroups", in *SOFSEM 2008: Theory and Practice of Computer Science*, Lecture Notes in Computer Science 4910, Springer, 2008, pp. 148–161, doi:[10.1007/978-3-540-77566-9_13](https://doi.org/10.1007/978-3-540-77566-9_13); read in the author copy <https://www.csc.liv.ac.uk/~igor/papers/sofsem2008.pdf>: Section 3, Theorem 1 (the fixed element Post correspondence problem).
