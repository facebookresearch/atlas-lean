# Forgetting the presheaf preserves colimits

Let $C$ be a category with all small limits. The functor that sends a $C$-valued presheafed space to its topological space and a morphism to its continuous map preserves all small colimits. In detail, take any colimit cocone of a small diagram of presheafed spaces. Its underlying space and continuous maps form a colimit cocone of the underlying diagram in topological spaces. The spaces and the indexing category are small in the universe of the hom-sets of $C$; this includes the empty diagram.

Source: Mathlib, [`AlgebraicGeometry.PresheafedSpace.forget_preservesColimits`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/PresheafedSpace/HasColimits.lean#L291 "AlgebraicGeometry.PresheafedSpace.forget_preservesColimits").
