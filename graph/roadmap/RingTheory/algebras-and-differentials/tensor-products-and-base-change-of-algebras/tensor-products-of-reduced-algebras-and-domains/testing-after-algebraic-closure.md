# Testing geometric reducedness over a field using its algebraic closure

Let $k$ be a field and $A$ a unital associative $k$-algebra, with the scalars acting centrally. Then $A$ is [geometrically reduced](geometric-reducedness-of-an-algebra.md) over $k$ if and only if the ring $\overline{k}\otimes_k A$ is reduced, where $\overline{k}$ is an algebraic closure of $k$. Reducedness means that an element with a positive power equal to zero must be zero. No finite-dimensionality or commutativity of $A$ is assumed.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.44.4, Tag 030V](https://stacks.math.columbia.edu/tag/030V), the equivalence of (4) with (5) under the source’s commutative-algebra convention. The pinned equivalence uses the fiberwise definition and also allows noncommutative algebras.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.isGeometricallyReduced_field_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Nilpotent/GeometricallyReduced.lean#L62 "Algebra.isGeometricallyReduced_field_iff").
