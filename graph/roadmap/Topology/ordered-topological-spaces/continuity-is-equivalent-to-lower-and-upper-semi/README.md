# Continuity is equivalent to lower and upper semicontinuity

For a map $f$ from a topological space to a linearly ordered set with its order topology, continuity is equivalent to both lower and upper semicontinuity: for each threshold $t$, the sets $\{x:t<f(x)\}$ and $\{x:f(x)<t\}$ are open.

## Idea

The two conditions test opposite families of rays. Together they test a subbasis, so no further open sets need to be checked.

## Statements

- [Continuity is the conjunction of the two semicontinuity conditions (`continuous_iff_lower_upperSemicontinuous`)](continuity-is-the-conjunction-of-the-two-semicon.md)

## In Mathlib

- [Lower semicontinuity tests whether a strict lower bound persists near each point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Semicontinuity/Defs.lean#L292 "LowerSemicontinuous")
- [Reduction of an infimum of upper semicontinuous functions to a countable subfamily on a hereditarily Lindelöf domain, for a separable densely ordered linear target with closed order](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Semicontinuity/Lindelof.lean#L58 "exists_countable_upperSemicontinuous_isGLB")
