# Membership for integer matrix semigroups of dimension six and intersection in dimension four are undecidable

No algorithm decides whether a given integer matrix of size at least six is a product of given matrices of that size, nor whether two finitely generated semigroups of integer matrices of size at least four meet; these are Markov's 1947 results.

Use the [membership problem](matrix-semigroup-membership-problem.md) and the [semigroup intersection problem](matrix-semigroup-intersection-problem.md) for integer matrices.

**Theorem (Markov).**

1. For every $n \geq 6$, membership is undecidable for semigroups of $n \times n$ integer matrices: no algorithm decides, given $n \times n$ integer matrices $A_1, \dots, A_K$ and $T$, whether $T = A_{i_1} A_{i_2} \cdots A_{i_p}$ for some $p \geq 1$ and indices $i_1, \dots, i_p$.
2. For every $n \geq 4$, semigroup intersection is undecidable for $n \times n$ integer matrices: no algorithm decides, given two finite sets of $n \times n$ integer matrices, whether the semigroups they generate have a common element.

Clause 1 is described in the source as the first undecidability result obtained outside mathematical logic and the theory of computing. Membership in dimension $4$ is also undecidable: Mikhailova's undecidability of membership in finitely generated subgroups of $\mathrm{SL}(4, \mathbb{Z})$ gives it after adding the inverses of the generators.

## Depends on

- [Membership problem for matrix semigroups](matrix-semigroup-membership-problem.md)
- [Semigroup intersection problem for matrix semigroups](matrix-semigroup-intersection-problem.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The Post correspondence problem is undecidable](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Binary Post correspondence as intersection with the diagonal](../free-monoids-and-words/pcp-as-diagonal-intersection.md)

## Expansion

For clause 2, apply the diagonal-intersection equivalence in $\{a,b\}^*\times\{a,b\}^*$ to instances with no empty–empty domino. An instance containing such a domino has a one-domino solution and can be mapped to a fixed positive matrix intersection instance, with both generating sets consisting only of the identity matrix. The matrix transfer requires an effective injective monoid homomorphism from $\{a,b\}^*$ to the monoid of $2\times2$ integer matrices. Use it on both coordinates in a block-diagonal $4\times4$ matrix and show that taking the images of the two finite generating sets preserves and reflects nonempty intersection. Extend the reduction to larger sizes by adjoining identity blocks.

For clause 1, identify and link the undecidable problem from which Markov reduces, give the construction of the generators and target in dimension six, and show that the original instance is positive exactly when the target is a nonempty product of those generators.

## Sources


- A. A. Markov, "On certain insoluble problems concerning matrices", *Doklady Akademii Nauk SSSR* 57(6):539–542, 1947 (original source, cited beside the copy read).
- R. Dong, "Recent advances in algorithmic problems for semigroups", *ACM SIGLOG News* 10(4):3–23, 2023, doi:10.1145/3636362.3636365; read as arXiv:2309.10943v1, whose numbering is used here: Section 1 (Markov's two results, the reformulation of the Post correspondence problem as semigroup intersection, and Mikhailova's result).
- R. Dong, "Recent advances in algorithmic problems for semigroups", ACM SIGLOG News 10(4):3–23 (2023), doi:10.1145/3636362.3636365; arXiv:2309.10943v1, Section 3.3, Remark 3.12, p. 11.

