# The radical of a homogeneous ideal is homogeneous

Let $A=\bigoplus_{d\in D} A_d$ be a commutative ring with identity, graded by a linearly ordered commutative additive monoid $D$ in which translation preserves and reflects the order. If $I$ is a homogeneous ideal of $A$, its ordinary radical $\sqrt I=\{x\in A:x^n\in I\text{ for some }n\ge1\}$ is homogeneous. In particular, for $x=\sum_d x_d$ in $\sqrt I$, each component $x_d$ belongs to $\sqrt I$.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Exercise (20.25), p. 122, first assertion and solution p. 229, for a commutative ring graded by the nonnegative integers; the order-compatible cancellative degree monoid is the pinned generalization.
- J. S. Milne, *Algebraic Geometry*, v6.10 (11 November 2024), <https://www.jmilne.org/math/CourseNotes/AG.pdf>, Chapter 6, §a, p. 132, second item following the component test for the total-degree grading of $k[X_0,\ldots,X_n]$ over an algebraically closed field $k$.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Ideal.IsHomogeneous.radical](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Radical.lean#L166 "Ideal.IsHomogeneous.radical").
