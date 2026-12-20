# Categories of opens and open neighbourhoods

For a point $x$ of a topological space $X$, the open neighbourhoods of $x$ are the open subsets of $X$ containing $x$, ordered by inclusion and so forming a category.

## Idea

Stalks are colimits over open neighbourhoods, and a continuous map pulls open sets back to open sets, giving functors between these categories.

## Statements

- [Open neighbourhoods of a point (`TopologicalSpace.OpenNhds`)](open-neighbourhoods-of-a-point.md)

## In Mathlib

- [Taking preimages along a continuous map is a functor between categories of open sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/TopCat/Opens.lean#L164 "TopologicalSpace.Opens.map")
- [Open neighbourhoods of a compact set restrict to open neighbourhoods of a smaller compact set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sets/BaseChangeNhds.lean#L56 "TopologicalSpace.Compacts.baseChangeOpenNhds")
