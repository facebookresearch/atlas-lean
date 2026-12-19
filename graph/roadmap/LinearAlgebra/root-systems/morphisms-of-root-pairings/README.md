# Morphisms of root pairings

A morphism of root pairings over the same ring consists of a forward linear map on weights, a backward linear map on coweights and a bijection of indices. The linear maps are adjoint for the two pairings. The weight map carries roots along the index bijection, and the coweight map carries coroots along its inverse.

## Idea

Think of a coweight as a measuring device for a weight. Measuring after the weight has been mapped must give the same scalar as first pulling the measuring device back.

## Statements

- [Maps preserving roots and coroots](maps-preserving-roots-and-coroots.md) (`RootPairing.Hom`)

## In Mathlib

- [Bundled objects for the category of root pairings (`RootPairingCat`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/RootSystem/RootPairingCat.lean#L41 "RootPairingCat").
