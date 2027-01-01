/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGSplitConeLeg

/-!
# Test the shifted projection on the identity summand
-/

open CategoryTheory CochainComplex
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGSplitConeLeg

universe u

-- Postcomposition by the identity recovers the native first cone projection.
example {k : Type u} [Field k] {A : DGCat k} {M N : RightModule k A}
    {n : ℤ} {f : M ⟶ N} (Q : ModuleConeModel f)
    (S : ModuleShiftModel Q.module (-n)) (T : ModuleShiftModel M (1 - n)) :
    ∃ l : S.module ⟶ T.module,
      ∀ (x : Aᵒᵖ) (r : ℤ),
        (moduleComponent l x).f r ≫ (T.valueIso x).hom.f r ≫
          ((M.toEnrichedFunctor.obj x).shiftFunctorObjXIso (1 - n) r (r + 1 - n)
            (by omega)).hom =
        (S.valueIso x).hom.f r ≫
          ((Q.module.toEnrichedFunctor.obj x).shiftFunctorObjXIso (-n) r (r - n)
            (by omega)).hom ≫
          (Q.valueIso x).hom.f (r - n) ≫
          (mappingCone.fst (moduleComponent f x)).val.v (r - n) (r + 1 - n) (by omega) := by
  obtain ⟨l, h⟩ := exists_leg Q (𝟙 M) S T
  refine ⟨l, fun x r => ?_⟩
  have e : moduleComponent (𝟙 M) x = 𝟙 _ := (moduleEvaluationFunctor x).map_id M
  rw [h, e, HomologicalComplex.id_f, Category.comp_id]
