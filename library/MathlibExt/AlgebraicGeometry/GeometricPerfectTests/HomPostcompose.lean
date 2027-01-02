/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleConeShiftModels

/-! # The homogeneous components of module postcomposition -/

public section

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGModuleConeShiftModels

universe u

variable {k : Type u} [CommRing k] {C : DGCat k} {P A B : RightModule k C}

/-- Postcomposition in the Hom complex acts by composition with the closed module cycle. -/
theorem homPostcompose_apply (q : A ⟶ B) {n : ℤ} (a : DGHom k n P A) :
    ((homPostcompose P q).f n).hom a = dgComp k a (moduleCycle q) (add_zero n) := by
  let g := dgClosedHomOf k (moduleCycle q) (DGFunctor.homEquivDGCycles k A B q).property
  have e := eHomWhiskerLeft_f_apply k (ForgetEnrichment.of (Cochains k) P) g n a
  rw [show dgClosedHom k g = moduleCycle q from dgClosedHom_dgClosedHomOf k _ _] at e
  refine Eq.trans ?_ e
  unfold homPostcompose eHomWhiskerLeft moduleUnitMap
  simp [g, MonoidalCategory.tensorHom_def]
  rfl

/-- Taking the homogeneous component of a postcomposition amounts to postcomposing the
corresponding ordinary cochain with the evaluated module map. -/
theorem homPostcompose_app (q : A ⟶ B) {n : ℤ} (a : DGHom k n P A) (x : Cᵒᵖ) :
    (DGFunctor.dgApp k n x (((homPostcompose P q).f n).hom a) : Cochain _ _ n) =
      (DGFunctor.dgApp k n x a : Cochain _ _ n).comp (Cochain.ofHom (moduleComponent q x))
        (add_zero n) := by
  rw [homPostcompose_apply, DGFunctor.dgApp_dgComp, dgComp_linearHomComplex,
    mul_zero, Int.negOnePow_zero, one_smul]
  congr 1
  rw [moduleCycle, DGFunctor.dgApp_homEquivDGCycles_apply, ← DGNatTrans.dgApp_eq_dgClosedHom]
  exact (Cochain.ext₀ _ _ fun _ ↦ rfl)

end MathlibExt.CategoryTheory.DGModuleConeShiftModels
