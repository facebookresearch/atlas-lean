# Ringed spaces with local stalks

A locally ringed space consists of a topological space $X$ and a sheaf $\mathcal{O}_X$ of commutative rings with identity. For each $x\in X$, the stalk $\mathcal{O}_{X,x}$ must be a local ring: it has exactly one maximal ideal.

## Idea

The local condition concerns germs at a single point. It does not ask for the ring of sections over each open set to be local.

## Statements

- [A space with local stalks](space-with-local-stalks.md)
- [Sections over a nonempty open set form a nontrivial ring](nontrivial-section-rings.md)
- [A nilpotent section has empty unit locus](nilpotent-unit-locus.md)

## In Mathlib

- [The structure sheaf](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/LocallyRingedSpace.lean#L75 "AlgebraicGeometry.LocallyRingedSpace.𝒪")
