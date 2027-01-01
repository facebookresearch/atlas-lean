/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import MathlibExt.CategoryTheory.DGModuleConeShiftModels

/-!
# Homogeneous comparison maps for a supplied module shift

A chosen shift of a DG module gives a degree-`n` closed map to the original
module. Reading the inverse value isomorphisms in the opposite direction
gives its graded inverse, up to the sign in enriched composition of cochains.
-/

public noncomputable section

open CategoryTheory Opposite CochainComplex CochainComplex.HomComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels

namespace MathlibExt.CategoryTheory.DGHomogeneousShiftComparison

universe u
variable {k : Type u} [Field k] {C : DGCat k} {M : RightModule k C} {n : ℤ}
    (S : ModuleShiftModel M n)

set_option backward.isDefEq.respectTransparency false

private def pointIso (x : Cᵒᵖ) (r s : ℤ) (e : r + n = s) :
    (S.module.toEnrichedFunctor.obj x).X r ≅ (M.toEnrichedFunctor.obj x).X s :=
  (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℤ) r).mapIso (S.valueIso x) ≪≫
    (M.toEnrichedFunctor.obj x).shiftFunctorObjXIso n r s e.symm

private def forward (x : Cᵒᵖ) :
    Cochain (S.module.toEnrichedFunctor.obj x) (M.toEnrichedFunctor.obj x) n :=
  Cochain.mk fun r s e => (pointIso S x r s e).hom

private def backwardMap (x : Cᵒᵖ) :
    Cochain (M.toEnrichedFunctor.obj x) (S.module.toEnrichedFunctor.obj x) (-n) :=
  Cochain.mk fun r s _ => (pointIso S x s r (by omega)).inv

private theorem forward_natural :
    DGFunctor.IsNatural (F := S.module) (G := M) (n := n) (forward S) := by
  rw [DGFunctor.isNatural_iff]
  intro x y p f
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex, smul_smul, mul_comm n p,
    Int.units_mul_self, one_smul]
  refine Cochain.ext _ _ fun r s hrs => ?_
  obtain rfl : s = r + p + n := by omega
  rw [Cochain.units_smul_v, Cochain.comp_v _ _ _ r (r + p) (r + p + n) rfl rfl,
    Cochain.comp_v _ _ _ r (r + n) (r + p + n) rfl (by omega)]
  change (p * n).negOnePow • _ ≫ (S.valueIso y).hom.f (r + p) ≫ _ =
    ((S.valueIso x).hom.f r ≫ _) ≫ _
  rw [← Category.assoc, S.action_eq, shiftActionDegree, mul_comm n p]
  simp only [Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, smul_smul, Int.units_mul_self, one_smul]

private theorem backward_natural :
    DGFunctor.IsNatural (F := M) (G := S.module) (n := -n) (backwardMap S) := by
  rw [DGFunctor.isNatural_iff]
  intro x y p f
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex, smul_smul, mul_comm (-n) p,
    Int.units_mul_self, one_smul, mul_neg, Int.negOnePow_neg]
  refine Cochain.ext _ _ fun i j hij => ?_
  obtain ⟨r, rfl⟩ : ∃ r, i = r + n := ⟨i - n, by omega⟩
  obtain rfl : j = r + p := by omega
  rw [Cochain.units_smul_v,
    Cochain.comp_v _ _ _ (r + n) (r + p + n) (r + p) (by omega) (by omega),
    Cochain.comp_v _ _ _ (r + n) r (r + p) (by omega) rfl]
  change (p * n).negOnePow • _ ≫ (pointIso S y (r + p) (r + p + n) rfl).inv =
    (pointIso S x r (r + n) rfl).inv ≫ _
  rw [← cancel_epi (pointIso S x r (r + n) rfl).hom, Linear.comp_units_smul,
    ← Category.assoc, Iso.hom_inv_id_assoc,
    ← cancel_mono (pointIso S y (r + p) (r + p + n) rfl).hom,
    Linear.units_smul_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (p * n).negOnePow • ((S.valueIso x).hom.f r ≫ _) ≫ _ =
    _ ≫ (S.valueIso y).hom.f (r + p) ≫ _
  rw [← Category.assoc, S.action_eq, shiftActionDegree, mul_comm n p]
  simp only [Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem forward_closed (x : Cᵒᵖ) : δ n (n + 1) (forward S x) = 0 := by
  have e : forward S x = (Cochain.ofHom (S.valueIso x).hom).rightUnshift n (zero_add _) := by
    refine Cochain.ext _ _ fun r s hrs => ?_
    rw [Cochain.rightUnshift_v _ _ _ r s hrs r (add_zero _), Cochain.ofHom_v]
    rfl
  rw [e, Cochain.δ_rightUnshift _ _ _ _ 1 (by omega), δ_ofHom, Cochain.rightUnshift_zero,
    smul_zero]

/-- For any specified shift by `n` of a right DG module over a field, the
pointwise comparisons form a closed degree-`n` module map back to the original
module. The inverse comparisons give a degree-`-n` map whose composites are
identities times the Koszul sign for the two degrees. -/
theorem exists_comparison :
    ∃ a : DGHom k n S.module M, dgDifferential k n a = 0 ∧
      (∀ (x : Cᵒᵖ) (r s : ℤ) (e : r + n = s),
        (DGFunctor.dgApp k n x a : Cochain _ _ n).v r s e =
          (S.valueIso x).hom.f r ≫
            ((M.toEnrichedFunctor.obj x).shiftFunctorObjXIso n r s e.symm).hom) ∧
      ∃ b : DGHom k (-n) M S.module,
        dgComp k a b (add_neg_cancel _) = (n * -n).negOnePow • dgId k S.module ∧
        dgComp k b a (neg_add_cancel _) = (-n * n).negOnePow • dgId k M := by
  let a := (DGFunctor.dgHomEquiv k S.module M n).symm
    ⟨forward S, DGFunctor.mem_natTransSubmodule.mpr (forward_natural S)⟩
  let b := (DGFunctor.dgHomEquiv k M S.module (-n)).symm
    ⟨backwardMap S, DGFunctor.mem_natTransSubmodule.mpr (backward_natural S)⟩
  have fa (x : Cᵒᵖ) : DGFunctor.dgApp k n x a = forward S x :=
    DGFunctor.dgApp_dgHomEquiv_symm_apply k _ x
  have fb (x : Cᵒᵖ) : DGFunctor.dgApp k (-n) x b = backwardMap S x :=
    DGFunctor.dgApp_dgHomEquiv_symm_apply k _ x
  refine ⟨a, ?_, ?_, b, ?_, ?_⟩
  · refine DGFunctor.dgHom_ext k fun x => ?_
    rw [DGFunctor.dgApp_dgDifferential, fa, map_zero, dgDifferential_linearHomComplex]
    exact forward_closed S x
  · intro x r s e
    rw [fa]
    rfl
  · refine DGFunctor.dgHom_ext k fun x => ?_
    rw [DGFunctor.dgApp_dgComp, fa, fb, Units.smul_def, map_zsmul, ← Units.smul_def,
      DGFunctor.dgApp_dgId, dgId_linearHomComplex]
    refine Cochain.ext _ _ fun r s hrs => ?_
    obtain rfl : r = s := by omega
    rw [dgComp_v k _ _ _ r (r + n) r rfl (by omega), Cochain.units_smul_v, Cochain.ofHom_v,
      HomologicalComplex.id_f]
    exact congrArg ((n * -n).negOnePow • ·) (pointIso S x r (r + n) rfl).hom_inv_id
  · refine DGFunctor.dgHom_ext k fun x => ?_
    rw [DGFunctor.dgApp_dgComp, fa, fb, Units.smul_def, map_zsmul, ← Units.smul_def,
      DGFunctor.dgApp_dgId, dgId_linearHomComplex]
    refine Cochain.ext _ _ fun r s hrs => ?_
    obtain rfl : r = s := by omega
    rw [dgComp_v k _ _ _ r (r - n) r (by omega) (by omega), Cochain.units_smul_v,
      Cochain.ofHom_v, HomologicalComplex.id_f]
    exact congrArg ((-n * n).negOnePow • ·) (pointIso S x (r - n) r (by omega)).inv_hom_id

end MathlibExt.CategoryTheory.DGHomogeneousShiftComparison
