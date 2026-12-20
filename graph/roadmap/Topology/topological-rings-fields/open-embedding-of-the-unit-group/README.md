# Open embedding of the unit group

Given a monoid $M$ with a topology, equip its units with their usual topology induced by the pair consisting of a unit and its inverse in $M\times M$. The open-units condition says that the map taking a unit to its underlying element is a homeomorphism onto an open subset of $M$.

## Idea

The condition controls more than which elements are invertible: the subspace topology on those elements must already detect their inverses. For a group with zero, the natural subset to examine is the complement of zero.

## Statements

- [The open embedding of the unit group (`IsOpenUnits`)](the-open-embedding-of-the-unit-group.md)

## In Mathlib

- [When inversion is continuous away from zero, units in a group with zero are homeomorphic to the subspace of nonzero points](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/GroupWithZero.lean#L144 "unitsHomeomorphNeZero")
- [An ordered group with zero in which each unit has its singleton as a neighbourhood, so the nonzero points form an open set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/WithZeroTopology.lean#L97 "WithZeroTopology.singleton_mem_nhds_of_units")
