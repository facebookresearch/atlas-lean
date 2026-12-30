# The orbit equivalence relation

Let a group $G$ act on a set $X$. The orbit equivalence relation on $X$ relates $x$ to $y$ precisely when $x=g\cdot y$ for some $g\in G$. Its classes are the orbits.

## Idea

Reaching another point by a group element is reversible: if $x=g\cdot y$, then $y=g^{-1}\cdot x$. Following one move by another uses the product in the group. These are the symmetry and transitivity of the relation.

Source: Mathlib, [`MulAction.orbitRel`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Defs.lean#L286 "MulAction.orbitRel").

## Statements

- [Equivalence of points under a group action](same-orbit.md)
- [Pretransitivity means at most one orbit](number-of-orbits.md) — uses the equivalence classes to characterize pretransitivity, including the empty action.
- [Stabilizer under restriction to a subgroup](stabilizer-under-restriction-to-a-subgroup.md): how the stabilizer of a point changes when only a subgroup acts.
