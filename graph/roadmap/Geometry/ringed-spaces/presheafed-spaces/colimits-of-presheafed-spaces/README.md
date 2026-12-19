# Colimits of presheafed spaces

If a category $C$ has all small limits, then every small diagram of $C$-valued presheafed spaces has a colimit. The underlying spaces and the indexing category are small in the universe of the hom-sets of $C$.

## Idea

The underlying space and the sections point in different directions. The underlying space is a colimit of spaces, but the maps on sections go back to the pieces. The existence theorem asks for limits in the category of values, not colimits.

Source: Mathlib, the module documentation of [`Mathlib/Geometry/RingedSpace/PresheafedSpace/HasColimits.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/PresheafedSpace/HasColimits.lean#L13-L33), ll. 13–33.

## Statements

- [Existence of small colimits](existence.md) — the universal property for compatible maps out of a diagram.
- [Forgetting the presheaf preserves colimits](underlying-space.md) — what remains of the colimit after forgetting the presheaves.

## Background

- [Presheafed spaces and their morphisms](../presheafed-spaces-and-their-morphisms/README.md)

## In Mathlib

- [Sections on an open of the colimit as a limit of section objects](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/PresheafedSpace/HasColimits.lean#L302 "AlgebraicGeometry.PresheafedSpace.colimitPresheafObjIsoComponentwiseLimit").
