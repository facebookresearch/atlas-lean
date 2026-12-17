# Testing an epi algebra on pure tensors with a unit factor

Suppose $R$ is a commutative semiring with identity and $A$ is an associative unital $R$-algebra. Then the multiplication map $A\otimes_R A\to A$ is injective if and only if

$$1\otimes a=a\otimes 1\quad\text{in }A\otimes_R A\quad\text{for every }a\in A.$$

The target algebra need not be commutative.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 04VN](https://stacks.math.columbia.edu/tag/04VN), Lemma 10.107.1, equality of the two maps into the tensor square in the commutative ring case.
- Silvana Bazzoni and Leonid Positselski, [*Matlis Category Equivalences for a Ring Epimorphism*](https://arxiv.org/pdf/1907.04973v1), arXiv:1907.04973v1 (11 July 2019), Introduction, pp. 1–2, for the tensor criterion on associative rings. The pinned statement also covers semirings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.isEpi_iff_forall_one_tmul_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Epi.lean#L31 "Algebra.isEpi_iff_forall_one_tmul_eq").
