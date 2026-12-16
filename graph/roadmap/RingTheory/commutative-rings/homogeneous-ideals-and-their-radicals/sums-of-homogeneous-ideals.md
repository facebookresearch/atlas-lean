# An arbitrary sum of homogeneous left ideals is homogeneous

Let $A=\bigoplus_{d\in D}A_d$ be an internally graded unital semiring. The degrees form an additive monoid $D$ with decidable equality; neither multiplication in $A$ nor addition in $D$ is assumed commutative. Let $(I_t)_{t\in T}$ be any family of homogeneous left ideals in $A$. Its sum, consisting of finite sums of elements drawn from the family, is again closed under all homogeneous-component projections. The indexing set $T$ need not be finite; for $T=\varnothing$ the sum is the zero ideal.

## Sources

- J. S. Milne, *Algebraic Geometry*, v6.10 (11 November 2024), <https://www.jmilne.org/math/CourseNotes/AG.pdf>, Chapter 6, §a, p. 132, last item in the list following the component test, for sums of graded ideals in the standard polynomial grading over an algebraically closed field. The pinned theorem is indexed by an arbitrary family in a graded semiring.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Ideal.IsHomogeneous.iSup](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Ideal.lean#L251 "Ideal.IsHomogeneous.iSup").
