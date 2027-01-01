/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeEtaleCoefficientSourceModels

/-!
# Ordinary morphisms in the DG category of étale coefficient complexes

Let `Λ` be any ring and `X` a scheme. For complexes of sheaves of left `Λ`-modules on the
small étale site of `X`, cochain maps correspond to degree-zero cocycles in the full Hom complex,
without quotienting by coboundaries. The map from the tensor unit corresponding to `f` sends
each lifted integer `r : LargeInt` in degree zero to `r • Cochain.ofHom f`.

## References

* [B. Keller, *Deriving DG categories* (§2)][keller1994deriving] (not read; unverified).
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NativeEtaleCoefficientSourceModels

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry
open GeneralEtaleCoefficientModels GeneralEtaleDerivedEnhancements
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.DGSource CochainComplex.HomComplex

section

universe v u
variable (R : Type v) [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

private def closedEquiv (F G : CochainComplex C ℤ) :
    (F ⟶ G) ≃ (ForgetEnrichment.of (Cochains R) F ⟶ ForgetEnrichment.of (Cochains R) G) := by
  let cycles : Cocycle F G 0 ≃ dgCycles R F G := Equiv.subtypeEquivRight fun z => by
    rw [Cocycle.mem_iff 0 1 rfl, mem_dgCycles, dgDifferential_linearHomComplex, zero_add]
  exact ((Cocycle.equivHom F G).toEquiv.trans cycles).trans
    (dgClosedHomEquiv R (ForgetEnrichment.of (Cochains R) F)
      (ForgetEnrichment.of (Cochains R) G)).symm

private lemma closedEquiv_apply {F G : CochainComplex C ℤ} (f : F ⟶ G) :
    dgClosedHom R (closedEquiv R F G f) = Cochain.ofHom f := by
  rw [closedEquiv, Equiv.trans_apply, dgClosedHomEquiv_symm_apply, dgClosedHom_dgClosedHomOf]
  rfl

end

/-- Construct the actual full native coefficient DG/ordinary unit comparison. -/
@[nolint defsWithUnderscore]
def native_coefficient_dg_ordinary (Λ : Type) [Ring Λ] (X : Scheme.{0}) :
  CoefficientDGOrdinarySource Λ X := by
  letI linear := coefficientLinear Λ X
  let V := Cochains LargeInt
  let unitZero := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat LargeInt))
  refine {
    ordinary := {
      toEnrichedCategory := coefficientDG Λ X
      homEquiv := fun {F G} => (closedEquiv LargeInt F G).trans
        (eHomEquiv V (X := ForgetEnrichment.of V F) (Y := ForgetEnrichment.of V G))
      homEquiv_id := ?_
      homEquiv_comp := ?_ }
    enrichment_normalization := rfl
    unit_zero := unitZero
    unit_normalization := ?_ }
  · intro F
    have h : closedEquiv LargeInt F F (𝟙 F) = 𝟙 (ForgetEnrichment.of V F) := by
      apply dgClosedHom_injective LargeInt
      rw [closedEquiv_apply, dgClosedHom_id]
      exact (dgId_linearHomComplex LargeInt F).symm
    exact (congrArg (eHomEquiv V) h).trans (eHomEquiv_id V _)
  · intro F G H f g
    have h : closedEquiv LargeInt F H (f ≫ g) =
        closedEquiv LargeInt F G f ≫ closedEquiv LargeInt G H g := by
      apply dgClosedHom_injective LargeInt
      rw [closedEquiv_apply, dgClosedHom_comp, closedEquiv_apply, closedEquiv_apply,
        dgCompZero_def, dgComp_linearHomComplex, Cochain.ofHom_comp]
      simp only [mul_zero, Int.negOnePow_zero, one_smul]
    exact (congrArg (eHomEquiv V) h).trans (eHomEquiv_comp V _ _)
  · intro F G f r
    let a := closedEquiv LargeInt F G f
    let eval : LargeInt →ₗ[LargeInt] Cochain F G 0 :=
      (unitZero.inv ≫ (ForgetEnrichment.homTo V a).f 0).hom
    have h : eval = LinearMap.toSpanSingleton LargeInt _ (Cochain.ofHom f) := by
      apply LinearMap.ext_ring
      rw [LinearMap.toSpanSingleton_apply_one]
      exact (dgClosedHom_def LargeInt a).symm.trans (closedEquiv_apply LargeInt f)
    simp only [eqToHom_refl, Category.comp_id]
    change eval r = r • Cochain.ofHom f
    rw [h, LinearMap.toSpanSingleton_apply]

end MathlibExt.AlgebraicGeometry.NativeEtaleCoefficientSourceModels
