# Multiplicative support of a submonoid

Let $S$ be a submonoid of a group $G$. Its multiplicative support is the subgroup formed by the elements $x\in S$ whose inverses in $G$ also belong to $S$. Its multiplication, identity and inversion are inherited from $G$.

## Idea

The support extracts the group part of $S$: every subgroup of the ambient group contained in $S$ is contained in the support as well.

Sources:

- [Mathlib, `Submonoid.mulSupport`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/Support.lean#L45 "Submonoid.mulSupport").
- [Mathlib, `Subgroup.gc_toSubmonoid_mulSupport`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/Support.lean#L60 "Subgroup.gc_toSubmonoid_mulSupport").

## Statements

- [The subgroup of elements reversible within a submonoid](the-subgroup-of-elements-reversible-within-a-sub.md)
- [The largest subgroup contained in a submonoid](the-largest-subgroup-contained-in-a-submonoid.md) — This characterizes the support by the subgroups it contains, in particular as the largest subgroup lying inside the submonoid.
