/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberConnecting
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Tactic

/-! A chain map whose homotopy cofiber is acyclic is a quasi-isomorphism. -/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {F G : ChainComplex C ℤ} (φ : F ⟶ G)

private lemma cofiberQuasiIso_rel (i : ℤ) :
    (ComplexShape.down ℤ).Rel i (i - 1) := by
  simp only [ComplexShape.down_Rel]
  omega

lemma isIso_homologyMap_pred_of_isZero_cofiber
    (hCF : ∀ n : ℤ, IsZero ((homotopyCofiber φ).homology n)) (i : ℤ) :
    IsIso (homologyMap φ (i - 1)) := by
  let S := cofiberSequence φ
  let hS : S.ShortExact := cofiberSequence_shortExact φ
  let j : ℤ := i - 1
  have hij : (ComplexShape.down ℤ).Rel i j := cofiberQuasiIso_rel i
  let δ := hS.δ i j hij
  have hι : homologyMap S.f j = 0 := (hCF j).eq_of_tgt _ _
  have hπ : homologyMap S.g i = 0 := (hCF i).eq_of_src _ _
  let T₁ : ShortComplex C :=
    ShortComplex.mk δ (homologyMap S.f j) (hS.δ_comp i j hij)
  have h₁ : T₁.Exact := hS.homology_exact₁ i j hij
  letI : Epi δ := (T₁.exact_iff_epi hι).mp h₁
  let T₃ : ShortComplex C :=
    ShortComplex.mk (homologyMap S.g i) δ (hS.comp_δ i j hij)
  have h₃ : T₃.Exact := hS.homology_exact₃ i j hij
  letI : Mono δ := (T₃.exact_iff_mono hπ).mp h₃
  letI : IsIso δ := isIso_of_mono_of_epi δ
  let E : F.homology j ≅ G.homology j :=
    (cofiberShiftHomologyIso F i).symm ≪≫ asIso δ
  have he : E.hom = homologyMap φ j := by
    change (cofiberShiftHomologyIso F i).inv ≫ δ = homologyMap φ j
    rw [show δ = (cofiberShiftHomologyIso F i).hom ≫ homologyMap φ j from
      cofiberSequence_δ φ i, ← Category.assoc,
      (cofiberShiftHomologyIso F i).inv_hom_id, Category.id_comp]
  change IsIso (homologyMap φ j)
  rw [← he]
  infer_instance

lemma isIso_homologyMap_of_isZero_cofiber
    (hCF : ∀ n : ℤ, IsZero ((homotopyCofiber φ).homology n)) (j : ℤ) :
    IsIso (homologyMap φ j) := by
  simpa only [add_sub_cancel_right] using
    isIso_homologyMap_pred_of_isZero_cofiber φ hCF (j + 1)

/-- A chain map with acyclic homotopy cofiber is a quasi-isomorphism. -/
lemma quasiIso_of_isZero_cofiber_homology
    (hCF : ∀ n : ℤ, IsZero ((homotopyCofiber φ).homology n)) : QuasiIso φ := by
  apply (quasiIso_iff φ).mpr
  intro j
  apply (quasiIsoAt_iff_isIso_homologyMap φ j).mpr
  exact isIso_homologyMap_of_isZero_cofiber φ hCF j

end HomologicalComplex
