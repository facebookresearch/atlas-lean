# Continuous functions vanishing at infinity

For topological spaces $\alpha$ and $\beta$ with a zero in $\beta$, a continuous function vanishing at infinity is a continuous function $f:\alpha\to\beta$ that tends to $0$ along the filter of complements of compact sets.

## Idea

Outside large compact sets the function is close to $0$. On a locally compact space these functions form the basic non-unital commutative C⋆-algebra, and adding a point at infinity turns them into continuous functions on the one-point compactification.

## Statements

- [Continuous maps tending to zero at infinity (`ZeroAtInftyContinuousMap`)](continuous-maps-tending-to-zero-at-infinity.md)

## In Mathlib

- [Extending by zero gives a continuous function on the one-point compactification](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/ZeroAtInftyUnitization.lean#L47 "ZeroAtInftyContinuousMap.toOnePoint")
