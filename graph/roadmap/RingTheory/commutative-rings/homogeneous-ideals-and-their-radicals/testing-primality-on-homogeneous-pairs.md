# Testing primality using only homogeneous elements

Let $A=\bigoplus_{d\in D} A_d$ be a commutative ring with identity, graded by a linearly ordered commutative additive monoid $D$ in which translation preserves and reflects the order. Let $I$ be a homogeneous ideal of $A$. Then $I$ is prime if and only if both conditions below hold:

1. $I\ne A$.
2. For all homogeneous $x$ and $y$ in $A$, if $xy\in I$, then $x\in I$ or $y\in I$.

The degrees of $x$ and $y$ may differ.

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, [§10.57, Tag 00JM](https://stacks.math.columbia.edu/tag/00JM), opening paragraph before Definition 10.57.1, the test on homogeneous factors for a proper homogeneous ideal of a commutative ring graded by the nonnegative integers. The pinned equivalence explicitly requires properness and permits the stated ordered degree monoids.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Ideal.IsHomogeneous.isPrime_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Radical.lean#L136 "Ideal.IsHomogeneous.isPrime_iff").
