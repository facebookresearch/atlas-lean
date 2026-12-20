# One-sided neighbourhoods, limits and continuity

Let $X$ be a linearly ordered set with a topology, $Y$ a topological space and $a\in X$. A map $f:X\to Y$ is continuous at $a$ exactly when it is continuous there both on $\{x:x\le a\}$ and on $\{x:a\le x\}$. Both tests include $a$; the topology on $X$ need not be the order topology.

## Idea

For any neighbourhood of the target value, the left and right tests each supply a neighbourhood of the source point. Their intersection controls the function on both sides at once.

## Statements

- [Continuity at a point from the two sides (`continuousAt_iff_continuous_left_right`)](continuity-at-a-point-from-the-two-sides.md)

## In Mathlib

- [A criterion for left neighbourhoods pulled back to a subset to be its filter of upper tails](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/AtTopBotIxx.lean#L37 "comap_coe_nhdsLT_eq_atTop_iff")
- [The strict left limit, with the function value as fallback when there is no limit or no approach from the left](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/LeftRightLim.lean#L54 "Function.leftLim")
- [Right-hand neighbourhoods have a basis of open intervals when a larger point exists in a linearly ordered space with the order topology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/LeftRightNhds.lean#L90 "nhdsGT_basis_of_exists_gt")
