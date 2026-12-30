/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Monad.BarAdjunction
public import MathlibExtTest.CategoryTheory.Monad.BarEilenbergMoore

/-!
# The free-forgetful adjunction bar on a pointed option algebra

Use the false-pointed Bool algebra from the literal EM client. The adjunction bar has two
faces with different values on Some None, and its counit evaluates None to false. The canonical
resolution comparison preserves the zero-degree carrier; negation changes the specified point
and induces a genuinely nonidentity bar map whose comparison square commutes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Monad
open MathlibExtTest.CategoryTheory.Monad.BarEilenbergMoore

namespace MathlibExtTest.CategoryTheory.Monad.AdjunctionBarClients

example :
    (adjLiteralAugmented alg).left.obj (Opposite.op (SimplexCategory.mk 1)) =
      Option (Option Bool) := rfl

example :
    (adjLiteralAugmented alg).left.map (SimplexCategory.δ (0 : Fin 2)).op
      (some none : Option (Option Bool)) = none := by
  change (((adjBar T.adj).map (SimplexCategory.δ (0 : Fin 2)).op).app alg).f
    (some none : Option (Option Bool)) = none
  rw [adjBar_map_δ_op_app]
  rfl

example :
    (adjLiteralAugmented alg).left.map (SimplexCategory.δ (1 : Fin 2)).op
      (some none : Option (Option Bool)) = some false := by
  change (((adjBar T.adj).map (SimplexCategory.δ (1 : Fin 2)).op).app alg).f
    (some none : Option (Option Bool)) = some false
  rw [adjBar_map_δ_op_app]
  rfl

example :
    (adjLiteralAugmented alg).hom.app (Opposite.op (SimplexCategory.mk 0))
      (none : Option Bool) = false := by
  rw [adjLiteralAugmented_hom_zero]
  rfl

example :
    (adjLiteralAugmented alg).hom.app (Opposite.op (SimplexCategory.mk 0))
      (some true : Option Bool) = true := by
  rw [adjLiteralAugmented_hom_zero]
  rfl

example :
    ((eqToIso (adjEvaluatedAugmented_obj_zero alg)).inv ≫
        (adjToEMComparison alg).left.app (Opposite.op (SimplexCategory.mk 0)))
      (some true : Option Bool) = some true := by
  rw [adjToEMComparison_left_zero]
  change (eqToHom (adjEvaluatedAugmented_obj_zero alg).symm ≫
    eqToHom (adjToEMComparison_obj_zero alg)) (some true : Option Bool) = some true
  rw [eqToHom_trans]
  rfl

example : (adjLiteralHom notHom).right false = true := by
  rw [adjLiteralHom_right]
  rfl

example :
    (adjLiteralHom notHom).left.app (Opposite.op (SimplexCategory.mk 0))
      (some true : Option Bool) = some false := by
  rw [adjLiteralHom_left_app]
  rfl

example :
    adjLiteralHom notHom ≫ adjLiteralToEMComparison (pointed true) =
      adjLiteralToEMComparison alg ≫ resolutionHom notHom :=
  adjLiteralToEMComparison_naturality notHom

/-- In degree one, the first unit insertion wraps the existing inner `none`. -/
example :
    (adjLiteralAugmented alg).left.map (SimplexCategory.σ (0 : Fin 2)).op
      (some none : Option (Option Bool)) = some (some none) := by
  change (((adjBar T.adj).map (SimplexCategory.σ (0 : Fin 2)).op).app alg).f
    (some none : Option (Option Bool)) = some (some none)
  rw [adjBar_map_σ_op_app]
  rfl

/-- The other degree-one insertion leaves `none` in the earlier inner position. -/
example :
    (adjLiteralAugmented alg).left.map (SimplexCategory.σ (1 : Fin 2)).op
      (some none : Option (Option Bool)) = some none := by
  change (((adjBar T.adj).map (SimplexCategory.σ (1 : Fin 2)).op).app alg).f
    (some none : Option (Option Bool)) = some none
  rw [adjBar_map_σ_op_app]
  rfl

/-- The first interior degree-two multiplication preserves the outer `some`. -/
example :
    (adjLiteralAugmented alg).left.map (SimplexCategory.δ (1 : Fin 3)).op
      (some none : Option (Option (Option Bool))) = some none := by
  change (((adjBar T.adj).map (SimplexCategory.δ (1 : Fin 3)).op).app alg).f
    (some none : Option (Option (Option Bool))) = some none
  rw [adjBar_map_δ_op_app]
  rfl

/-- At the same input, the outer degree-two face instead returns `none`. -/
example :
    (adjLiteralAugmented alg).left.map (SimplexCategory.δ (0 : Fin 3)).op
      (some none : Option (Option (Option Bool))) = none := by
  change (((adjBar T.adj).map (SimplexCategory.δ (0 : Fin 3)).op).app alg).f
    (some none : Option (Option (Option Bool))) = none
  rw [adjBar_map_δ_op_app]
  rfl

end MathlibExtTest.CategoryTheory.Monad.AdjunctionBarClients
