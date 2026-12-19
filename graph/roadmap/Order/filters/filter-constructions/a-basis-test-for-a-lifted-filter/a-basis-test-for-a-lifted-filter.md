# A basis test for a lifted filter

A family is a basis of a filter if its members belong to the filter and each filter member contains one of them. Let $F$ have basis sets $S_i$ at the admissible indices $i$, and let $g$ be monotone from subsets to filters. At each $i$, suppose $g(S_i)$ has basis sets $U_{ij}$ at its admissible indices $j$. The lift of $F$ by $g$ is the infimum, in the filter order, of $g(S)$ over all members $S$ of $F$. A set belongs to the lift of $F$ by $g$ exactly when it contains some $U_{ij}$ with both $i$ and $j$ admissible.

## Sources

- Mathlib, [`Filter.HasBasis.mem_lift_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/Lift.lean#L45 "Filter.HasBasis.mem_lift_iff").
