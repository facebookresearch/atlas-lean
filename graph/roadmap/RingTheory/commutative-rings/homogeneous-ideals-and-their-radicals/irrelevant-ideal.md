# The irrelevant ideal of a graded semiring

Let $A=\bigoplus_{d\in D} A_d$ be a unital semiring, not necessarily commutative. Suppose $D$ is a commutative additive monoid with decidable equality and its canonical partial order: $d\le e$ if and only if $e=d+c$ for some $c\in D$. The **irrelevant ideal** is the homogeneous left ideal given by the kernel of projection to degree zero. In terms of the finite-support decomposition $x=\sum_d x_d$, it is

$$A_+=\{x\in A:x_0=0\}.$$

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, [§10.56, Tag 00JL](https://stacks.math.columbia.edu/tag/00JL), opening paragraph: the positive-degree summands for a commutative ring graded by the nonnegative integers. The pinned definition uses the degree-zero projection for the stated class of monoids and semirings.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [HomogeneousIdeal.irrelevant](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Ideal.lean#L571 "HomogeneousIdeal.irrelevant"), [HomogeneousIdeal.mem_irrelevant_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Ideal.lean#L581 "HomogeneousIdeal.mem_irrelevant_iff").
