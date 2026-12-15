# An arbitrary intersection of homogeneous left ideals is homogeneous

Let $A=\bigoplus_{d\in D}A_d$ be an internally graded unital semiring. The degrees form an additive monoid $D$ with decidable equality; neither multiplication in $A$ nor addition in $D$ is assumed commutative. If $(I_t)_{t\in T}$ is a family of homogeneous left ideals in $A$, then $\bigcap_{t\in T} I_t$ is homogeneous. Thus each homogeneous component of an element common to the family is again common to the family. The empty intersection is the whole semiring.

## Sources

- J. S. Milne, *Algebraic Geometry*, v6.10 (11 November 2024), <https://www.jmilne.org/math/CourseNotes/AG.pdf>, Chapter 6, §a, p. 132, last item following the component test, for intersections of graded ideals for the total-degree grading of $k[X_0,\ldots,X_n]$ over an algebraically closed field $k$; the pinned theorem allows any indexed family and an arbitrary monoid grading of a semiring.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Ideal.IsHomogeneous.iInf](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Ideal.lean#L260 "Ideal.IsHomogeneous.iInf").
