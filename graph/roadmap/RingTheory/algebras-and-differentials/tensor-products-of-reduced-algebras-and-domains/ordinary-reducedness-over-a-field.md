# A geometrically reduced algebra over a field is reduced

Let $A$ be an associative unital algebra over a field $k$. If $A$ is geometrically reduced over $k$, then $A$ itself is reduced: for $a\in A$, the condition $a^n=0$ for some integer $n>0$ forces $a=0$. The conclusion is about the original ring $A$; no assumption that $k$ is perfect is needed.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.43.1, §10.43](https://stacks.math.columbia.edu/tag/05DS), applied to the identity field extension for commutative algebras. The pinned implication allows an associative algebra with central scalars.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.isReduced_of_isGeometricallyReduced](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Nilpotent/GeometricallyReduced.lean#L85 "Algebra.isReduced_of_isGeometricallyReduced").
