# Subgroups and their topological closures

For a group $G$ equipped with a topology, a closed subgroup consists of a subset containing the identity and closed under multiplication and inversion, together with the condition that this subset is closed in $G$. The definition does not require the group operations to be continuous.

## Idea

In a topological group, taking the closure of a subgroup cannot introduce a failure of the subgroup laws: continuity of the operations keeps products and inverses inside the closure.

## Statements

- [A subgroup with closed carrier (`ClosedSubgroup`)](the-data-of-a-closed-subgroup.md)
- [Topologically quasinormal subgroup](is-topologically-quasinormal.md) — Adds a condition comparing closures of products with other closed subgroups.
- [Kourovka Problem 9.33 (the Kümmich–Scheerer conjecture)](topologically-quasinormal-is-normal.md) — Asks when that product-closure condition forces a closed subgroup to be normal.
- [Topologically quasinormal subgroups of connected locally compact groups are normal](topologically-quasinormal-is-normal-hold.md) — Gives the normality conclusion under connectedness, local compactness and Hausdorff separation.

## In Mathlib

- [The subgroup carried by the closure of a subgroup in a topological group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/Subgroup.lean#L40 "Subgroup.topologicalClosure")
