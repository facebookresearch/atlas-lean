# Geometric reducedness descends along an injective algebra map over a field

Let $A$ and $B$ be associative unital algebras over a field $k$, and suppose $f:A\to B$ is an injective $k$-algebra homomorphism. If $B$ is [geometrically reduced](geometric-reducedness-of-an-algebra.md) over $k$, then $A$ is geometrically reduced over $k$. The target rather than the source is assumed geometrically reduced; neither algebra needs to be commutative.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.43.2, Tag 030T](https://stacks.math.columbia.edu/tag/030T), part (1), for a subalgebra of a commutative algebra. The pinned result is expressed for an injective algebra homomorphism and allows associative algebras.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.IsGeometricallyReduced.of_injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Nilpotent/GeometricallyReduced.lean#L78 "Algebra.IsGeometricallyReduced.of_injective").
