# Testing membership in a homogeneous ideal by degree

Let $A=\bigoplus_{d\in D}A_d$ be an internally graded unital semiring. The degrees form an additive monoid $D$ with decidable equality; neither multiplication in $A$ nor addition in $D$ is assumed commutative. Here the $A_d$ are additive submonoids, $1\in A_0$, and $A_d A_e\subseteq A_{d+e}$. Each $x\in A$ has a unique finite-support expansion $x=\sum_d x_d$ with $x_d\in A_d$. Let $I$ be a homogeneous left ideal, meaning that it contains every component of each of its elements. For all $x\in A$,

$$ x\in I\quad\Longleftrightarrow\quad (\forall d\in D)\;x_d\in I. $$

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, (20.21), p. 122, for graded submodules over a commutative ring, applied to the ring as its own module.
- J. S. Milne, *Algebraic Geometry*, v6.10 (11 November 2024), <https://www.jmilne.org/math/CourseNotes/AG.pdf>, Chapter 6, §a, p. 132, displayed membership equivalence for the total-degree grading of $k[X_0,\ldots,X_n]$ over an algebraically closed field $k$; the semiring and degree-monoid generality is not asserted there.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Ideal.IsHomogeneous.mem_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Ideal.lean#L61 "Ideal.IsHomogeneous.mem_iff"), [Ideal.IsHomogeneous](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Ideal.lean#L59 "Ideal.IsHomogeneous").
