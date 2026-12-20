# Priestley spaces and Esakia morphisms

For a preordered topological space $X$, the Priestley separation condition says: whenever $x\not\le y$, some set that is both open and closed contains $x$, omits $y$, and contains every point above any of its members. Compactness is not part of this condition here.

## Idea

An upper set that contains the smaller of two comparable points must contain the larger. The separation test uses exactly the orientation in which such a set can distinguish the points.

## Statements

- [Separating an ordered pair by a clopen upper set (`PriestleySpace`)](separating-an-ordered-pair-by-a-clopen-upper-set.md)

## In Mathlib

- [An Esakia morphism is continuous and monotone, and every point above an image lifts to a point above its preimage](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/Hom/Esakia.lean#L47 "EsakiaHom")
- [Bundling a clopen set with the property of being upward closed](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sets/Order.lean#L27 "ClopenUpperSet")
