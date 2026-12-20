# Priestley separation by clopen upper sets

For a preordered topological space $X$, the Priestley separation condition says: whenever $x\not\le y$, some set that is both open and closed contains $x$, omits $y$, and contains every point above any of its members. Compactness is not part of this condition here.

## Idea

An upper set that contains the smaller of two comparable points must contain the larger. The separation test uses exactly the orientation in which such a set can distinguish the points.

## Statements

- [Separating an ordered pair by a clopen upper set (`PriestleySpace`)](separating-an-ordered-pair-by-a-clopen-upper-set.md)

## In Mathlib

- [Bundling a clopen set with the property of being upward closed](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sets/Order.lean#L27 "ClopenUpperSet")
