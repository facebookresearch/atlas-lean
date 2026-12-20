# Topological groups with zero and open unit groups

Given a monoid $M$ with a topology, equip its units with their usual topology induced by the pair consisting of a unit and its inverse in $M\times M$. The open-units condition says that the map taking a unit to its underlying element is a homeomorphism onto an open subset of $M$.

## Idea

The condition controls more than which elements are invertible: the subspace topology on those elements must already detect their inverses. For a group with zero, the natural subset to examine is the complement of zero.

## Statements

- [The open embedding of the unit group (`IsOpenUnits`)](the-open-embedding-of-the-unit-group.md)

## In Mathlib

- [Continuity of inversion away from zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/GroupWithZero.lean#L79 "ContinuousInv₀")
- [Strict lower intervals around zero in the topology on an ordered value group with zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/WithZeroTopology.lean#L64 "WithZeroTopology.hasBasis_nhds_zero")
