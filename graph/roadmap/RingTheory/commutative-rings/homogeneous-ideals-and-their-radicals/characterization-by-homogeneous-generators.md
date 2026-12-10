# Homogeneous generators characterize homogeneous ideals

Let $A=\bigoplus_{d\in D}A_d$ be an internally graded unital semiring. The degrees form an additive monoid $D$ with decidable equality; neither multiplication in $A$ nor addition in $D$ is assumed commutative. Call $s\in A$ homogeneous if $s\in A_d$ for some $d\in D$. A left ideal $I$ is closed under projection to every homogeneous component if and only if some set $S$ of homogeneous elements generates $I$ as a left ideal. The set $S$ need not be finite, and its elements need not have the same degree.

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, [§10.57, Tag 00JM](https://stacks.math.columbia.edu/tag/00JM), opening paragraph before Definition 10.57.1, the generating-set characterization for nonnegatively integer-graded commutative rings, not the arbitrary monoid-graded semiring statement.
- J. S. Milne, *Algebraic Geometry*, v6.10 (11 November 2024), <https://www.jmilne.org/math/CourseNotes/AG.pdf>, Chapter 6, §a, p. 132, first item following the component test for the total-degree grading of $k[X_0,\ldots,X_n]$ over an algebraically closed field $k$; no finite generation conclusion is part of the credited equivalence.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Ideal.IsHomogeneous.iff_exists](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Ideal.lean#L208 "Ideal.IsHomogeneous.iff_exists").
