# Neighbourhood filters and limits

For a point $x$ of a topological space $X$, the neighbourhood filter of $x$ is the infimum of the principal filters of the open sets containing $x$; its members are the subsets of $X$ that contain an open set containing $x$. Here filters are ordered so that $F\le G$ means that every member of $G$ belongs to $F$, and the principal filter of a set $U$ consists of all supersets of $U$.

## Idea

Limits, continuity and closure are all expressed through this filter: a function tends to a point when preimages of its neighbourhoods are large, and ultrafilters converging to points detect open and closed sets.

## Statements

- [The neighbourhood filter of a point (`nhds`)](the-neighbourhood-filter-of-a-point.md)
- [The neighbourhood filter of a set (`nhdsSet`)](the-neighbourhood-filter-of-a-set.md): Generalizes the main definition from points to sets.

## In Mathlib

- [The open sets containing a point form a basis of its neighbourhood filter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Neighborhoods.lean#L36 "nhds_basis_opens")
- [A set is a neighbourhood of a set exactly when it is a neighbourhood of each of its points](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/NhdsSet.lean#L45 "mem_nhdsSet_iff_forall")
- [A chosen limit of an ultrafilter, when one exists](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Defs/Ultrafilter.lean#L29 "Ultrafilter.lim")
- [A set is open exactly when it belongs to every ultrafilter converging to one of its points](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Ultrafilter.lean#L36 "isOpen_iff_ultrafilter")
