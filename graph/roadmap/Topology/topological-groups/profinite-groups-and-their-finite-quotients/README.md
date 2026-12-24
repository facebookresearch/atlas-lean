# Profinite groups and their finite quotients

A profinite group is a compact Hausdorff totally disconnected space equipped with a group law for which multiplication and inversion are continuous.

## Idea

An open normal subgroup gives a discrete quotient, which is finite by compactness. Taking all these quotients retains enough information to recover the original topological group.

## Statements

- [Profinite groups (`ProfiniteGrp`)](profinite-groups.md)
- [Closed subgroups as profinite groups](closed-subgroups-as-profinite-groups.md): the group structure and topology on a closed subgroup.

## In Mathlib

- [A profinite group is topologically isomorphic to the inverse limit of its quotients by open normal subgroups](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Category/ProfiniteGrp/Limits.lean#L143 "ProfiniteGrp.continuousMulEquivLimittoFiniteQuotientFunctor")
