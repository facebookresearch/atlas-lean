# Colimits of locally ringed spaces

Every diagram of locally ringed spaces indexed by a small category has a colimit in locally ringed spaces. In other words, it has a compatible family of maps to a locally ringed space through which every other compatible family factors uniquely.

## Idea

The two basic constructions are the coproduct, which assembles a family, and the coequalizer, which imposes identifications. Here one can form both in ringed spaces and retain the local condition on stalks.

## Statements

- [Existence of small colimits](small-colimits.md)
- [The coproduct of a family](coproduct.md)
- [The coequalizer of a parallel pair](coequalizer.md)
- [Passing to ringed spaces preserves colimits](forgetting-locality.md)
- [The empty locally ringed space is initial](empty-space.md)

## Background

- [Morphisms of locally ringed spaces](../morphisms/README.md)

## In Mathlib

- [The stalk maps of the ringed-space coequalizer projection are local](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/LocallyRingedSpace/HasColimits.lean#L219 "AlgebraicGeometry.LocallyRingedSpace.HasCoequalizer.coequalizer_π_stalk_isLocalHom")
