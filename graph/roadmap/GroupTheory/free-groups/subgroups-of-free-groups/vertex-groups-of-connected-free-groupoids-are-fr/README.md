# Vertex groups of connected free groupoids are free

Let $\mathcal G$ be a nonempty connected groupoid, so all its arrows are invertible and any two objects can be joined by an arrow. Take its objects and hom-sets in the same universe. Suppose a directed graph on the objects is equipped with an interpretation of each edge as an arrow with the same endpoints. Assume that, for each group $K$ in that universe, every labelling of these edges by elements of $K$ extends to exactly one functor from $\mathcal G$ to the one-object category of $K$. For any object $r$, the group of arrows $r\to r$, with composition and identity at $r$, is free: it is isomorphic to a free group on a set in that universe.

## Idea

Choose tree paths from the base vertex to the other vertices. A generating edge gives a loop by following the tree to its start, traversing the edge, then returning along the tree. The edges not used by the tree supply a free basis.

Sources:

- Main statement: Mathlib, [IsFreeGroupoid.endIsFreeOfConnectedFree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/NielsenSchreier.lean#L317 "IsFreeGroupoid.endIsFreeOfConnectedFree").
- Idea: Mathlib, [IsFreeGroupoid.SpanningTree.endIsFree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/NielsenSchreier.lean#L239 "IsFreeGroupoid.SpanningTree.endIsFree").

## Statements

- [Freeness of the loop group at a vertex](loop-group-freeness.md) — `IsFreeGroupoid.endIsFreeOfConnectedFree`.
