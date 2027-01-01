/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeneralMotivicBundleFrameMaps

/-!
# Coordinates of a finite free sheaf

For the free sheaf on `Fin n` over a scheme, projecting the `i`-th inclusion onto the `j`-th
coordinate gives the identity if `i = j` and zero otherwise. The coordinate endomorphisms
sum to the identity, including in rank zero.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.GeneralMotivicBundleFrameMaps

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

/-- On a free generator the coordinate projection is the Kronecker delta. -/
public theorem ιFree_freeCoordinate {X : Scheme.{0}} {n : ℕ} (i j : Fin n) :
    SheafOfModules.ιFree i ≫ freeCoordinate X n j = if i = j then 𝟙 _ else 0 := by
  apply (SheafOfModules.unit X.ringCatSheaf).unitHomEquiv.injective
  exact congrFun (Equiv.apply_symm_apply (SheafOfModules.freeHomEquiv _) _) i

/-- The coordinate projections and inclusions sum to the identity of the finite free sheaf. -/
public theorem sum_freeCoordinate_ιFree (X : Scheme.{0}) (n : ℕ) :
    ∑ j, freeCoordinate X n j ≫ SheafOfModules.ιFree j = 𝟙 _ := by
  apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) (Fin n))
  intro i
  change SheafOfModules.ιFree (R := X.ringCatSheaf) i ≫ _ = SheafOfModules.ιFree i ≫ 𝟙 _
  rw [Preadditive.comp_sum, Category.comp_id]
  simp only [← Category.assoc, ιFree_freeCoordinate, ite_comp, Category.id_comp, zero_comp]
  simp

end MathlibExt.AlgebraicGeometry.GeneralMotivicBundleFrameMaps
