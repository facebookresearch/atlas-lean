# Units of a submonoid inside the ambient unit group

Let $S$ be a submonoid of a monoid $M$. In the group $M^\times$ of two-sided units, take those $u$ for which both the underlying element of $u$ and that of its inverse belong to $S$. They form the unit subgroup associated to $S$, with the multiplication, inverse and identity of $M^\times$.

## Idea

Testing both the element and its inverse distinguishes an ambient unit from an element invertible within $S$ itself: the allowed units form a group isomorphic to the unit group of $S$.

Sources:

- [Mathlib, `Submonoid.units`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/Units.lean#L47 "Submonoid.units").
- [Mathlib, `Submonoid.unitsEquivUnitsType`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/Units.lean#L143 "Submonoid.unitsEquivUnitsType").

## Statements

- [The subgroup of units internal to a submonoid](the-subgroup-of-units-internal-to-a-submonoid.md)
- [Two descriptions of the units inside a submonoid](two-descriptions-of-the-units-inside-a-submonoid.md) — This identifies the subgroup constructed inside the ambient unit group with the units computed within the submonoid.
