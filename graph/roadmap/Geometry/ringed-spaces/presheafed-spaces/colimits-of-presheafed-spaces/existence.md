# Existence of small colimits

Suppose a category $C$ admits all small limits. Then every small diagram of $C$-valued presheafed spaces has a colimit. That is, for any such diagram there is a presheafed space $L$ with compatible morphisms from its objects to $L$. Every compatible family of morphisms from the diagram to one presheafed space $Y$ factors through a unique morphism $L\to Y$.

Here the underlying spaces and the indexing category (objects and arrows) are small in the universe of the hom-sets of $C$. The indexing category may be empty.

Source: Mathlib, [`AlgebraicGeometry.PresheafedSpace.instHasColimits`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/PresheafedSpace/HasColimits.lean#L285 "AlgebraicGeometry.PresheafedSpace.instHasColimits").
