/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.OpenCohomology

import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The Mayer-Vietoris sequence for sheaves of modules

For two open sets `A` and `B`, the free sheaves of modules on `A ⊓ B`, on `A` and `B`, and on
`A ⊔ B` form a short exact sequence. This gives the Mayer-Vietoris sequence for the cohomology of
open sets with values in a sheaf of modules, with its compatibilities with restriction and with
morphisms.
-/

public noncomputable section

universe w u

namespace MathlibExt.Algebra.Category.ModuleCat.OpenCohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MathlibExt.Algebra.Category.ModuleCat.FlasqueModules
open MathlibExt.Algebra.Category.ModuleCat.SectionRestriction

variable {X : TopCat.{u}} {R : TopCat.Sheaf RingCat.{u} X}

section Complex

variable (R) (A B : Opens X)

private theorem mv_zero :
    biprod.lift (freeOpenMap R (homOfLE (inf_le_left : A ⊓ B ≤ A)))
      (-freeOpenMap R (homOfLE (inf_le_right : A ⊓ B ≤ B))) ≫
        biprod.desc (freeOpenMap R (homOfLE (le_sup_left : A ≤ A ⊔ B)))
          (freeOpenMap R (homOfLE (le_sup_right : B ≤ A ⊔ B))) = 0 := by
  rw [biprod.lift_desc, Preadditive.neg_comp, freeOpenMap_comp, freeOpenMap_comp, add_neg_cancel]

/-- The complex of free sheaves of modules attached to two open sets. -/
private abbrev mvComplex : ShortComplex (SheafOfModules.{u} R) :=
  ShortComplex.mk _ _ (mv_zero R A B)

private instance mv_epi :
    Epi (biprod.desc (freeOpenMap R (homOfLE (le_sup_left : A ≤ A ⊔ B)))
      (freeOpenMap R (homOfLE (le_sup_right : B ≤ A ⊔ B)))) := by
  refine ⟨fun {F} k l hkl ↦ (freeOpenEquiv F (A ⊔ B)).injective ?_⟩
  have h₁ := congrArg (biprod.inl ≫ ·) hkl
  have h₂ := congrArg (biprod.inr ≫ ·) hkl
  simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc] at h₁ h₂
  refine eq_of_res_eq F A B _ _ ?_ ?_
  · refine (freeOpenEquiv_map_comp (homOfLE le_sup_left) k).symm.trans ?_
    rw [h₁]
    exact freeOpenEquiv_map_comp (homOfLE le_sup_left) l
  · refine (freeOpenEquiv_map_comp (homOfLE le_sup_right) k).symm.trans ?_
    rw [h₂]
    exact freeOpenEquiv_map_comp (homOfLE le_sup_right) l

private theorem mv_desc {F : SheafOfModules.{u} R} (k : freeOpen R A ⊞ freeOpen R B ⟶ F)
    (hk : biprod.lift (freeOpenMap R (homOfLE (inf_le_left : A ⊓ B ≤ A)))
      (-freeOpenMap R (homOfLE (inf_le_right : A ⊓ B ≤ B))) ≫ k = 0) :
    ∃ l : freeOpen R (A ⊔ B) ⟶ F, biprod.desc (freeOpenMap R (homOfLE (le_sup_left : A ≤ A ⊔ B)))
      (freeOpenMap R (homOfLE (le_sup_right : B ≤ A ⊔ B))) ≫ l = k := by
  have h₁ : freeOpenMap R (homOfLE (inf_le_left : A ⊓ B ≤ A)) ≫ biprod.inl ≫ k =
      freeOpenMap R (homOfLE (inf_le_right : A ⊓ B ≤ B)) ≫ biprod.inr ≫ k := by
    rw [biprod.lift_eq, Preadditive.add_comp, Preadditive.neg_comp, Preadditive.neg_comp,
      add_neg_eq_zero] at hk
    simpa only [Category.assoc] using hk
  obtain ⟨e, he₁, he₂⟩ := exists_glue F A B (freeOpenEquiv F A (biprod.inl ≫ k))
    (freeOpenEquiv F B (biprod.inr ≫ k)) (by
      refine (freeOpenEquiv_map_comp (homOfLE inf_le_left) _).symm.trans ?_
      rw [h₁]
      exact freeOpenEquiv_map_comp (homOfLE inf_le_right) _)
  refine ⟨(freeOpenEquiv F (A ⊔ B)).symm e, ?_⟩
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [biprod.inl_desc_assoc]
    refine (freeOpenEquiv F A).injective ?_
    rw [freeOpenEquiv_map_comp, Equiv.apply_symm_apply]
    exact he₁
  · rw [biprod.inr_desc_assoc]
    refine (freeOpenEquiv F B).injective ?_
    rw [freeOpenEquiv_map_comp, Equiv.apply_symm_apply]
    exact he₂

private theorem mvComplex_shortExact : (mvComplex R A B).ShortExact := by
  have hmono : Mono (biprod.lift (freeOpenMap R (homOfLE (inf_le_left : A ⊓ B ≤ A)))
      (-freeOpenMap R (homOfLE (inf_le_right : A ⊓ B ≤ B)))) := by
    have h : Mono (biprod.lift (freeOpenMap R (homOfLE (inf_le_left : A ⊓ B ≤ A)))
        (-freeOpenMap R (homOfLE (inf_le_right : A ⊓ B ≤ B))) ≫ biprod.fst) := by
      rw [biprod.lift_fst]
      exact mono_freeOpenMap _
    exact mono_of_mono _ biprod.fst
  exact
    { exact := ShortComplex.exact_of_g_is_cokernel _
        (CokernelCofork.IsColimit.ofπ' _ (mv_zero R A B) fun k hk ↦
          ⟨(mv_desc R A B k hk).choose, (mv_desc R A B k hk).choose_spec⟩)
      mono_f := hmono
      epi_g := mv_epi R A B }

end Complex

variable [HasExt.{w} (SheafOfModules.{u} R)] {M N : SheafOfModules.{u} R} {q : ℕ}

/-- The connecting map of the Mayer-Vietoris sequence. -/
def delta {A B : Opens X} (η : Coh (A ⊓ B) M q) : Coh (A ⊔ B) M (q + 1) :=
  (mvComplex_shortExact R A B).extClass.comp η (by lia)

variable {A B : Opens X}

theorem delta_add (η θ : Coh (A ⊓ B) M q) : delta (η + θ) = delta η + delta θ := by
  rw [delta, delta, delta, Abelian.Ext.comp_add]

theorem delta_zero : delta (0 : Coh (A ⊓ B) M q) = 0 := by
  rw [delta, Abelian.Ext.comp_zero]

theorem mapCoh_delta (φ : M ⟶ N) (η : Coh (A ⊓ B) M q) :
    mapCoh φ (delta η) = delta (mapCoh φ η) := by
  rw [mapCoh_def, mapCoh_def, delta, delta, Abelian.Ext.comp_assoc_of_third_deg_zero]

theorem restrict_delta {A' B' : Opens X} (hA : A' ≤ A) (hB : B' ≤ B) (η : Coh (A ⊓ B) M q) :
    restrict (sup_le_sup hA hB) (delta η) = delta (restrict (inf_le_inf hA hB) η) := by
  let τ : mvComplex R A' B' ⟶ mvComplex R A B :=
    { τ₁ := freeOpenMap R (homOfLE (inf_le_inf hA hB))
      τ₂ := biprod.map (freeOpenMap R (homOfLE hA)) (freeOpenMap R (homOfLE hB))
      τ₃ := freeOpenMap R (homOfLE (sup_le_sup hA hB))
      comm₁₂ := by
        refine biprod.hom_ext _ _ ?_ ?_
        · simp only [Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc,
            freeOpenMap_comp]
        · simp only [Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc,
            Preadditive.neg_comp, Preadditive.comp_neg, freeOpenMap_comp]
      comm₂₃ := by
        refine biprod.hom_ext' _ _ ?_ ?_
        · simp only [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc,
            freeOpenMap_comp]
        · simp only [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
            freeOpenMap_comp] }
  have h := (mvComplex_shortExact R A' B').extClass_naturality (mvComplex_shortExact R A B) τ
  rw [restrict_def, restrict_def, delta, delta]
  refine (Abelian.Ext.comp_assoc (a₁₂ := 1) _ _ _ (by lia) (by lia) (by lia)).symm.trans ?_
  refine (congrArg (fun x ↦ Abelian.Ext.comp x η (by lia)) h.symm).trans ?_
  exact Abelian.Ext.comp_assoc_of_second_deg_zero _ _ _ _

/-- A class on a biproduct is the sum of its components. -/
private theorem biprod_decomp {P Q : SheafOfModules.{u} R} (x : Abelian.Ext (P ⊞ Q) M q) :
    x = (Abelian.Ext.mk₀ biprod.fst).comp ((Abelian.Ext.mk₀ biprod.inl).comp x (zero_add q))
        (zero_add q) +
      (Abelian.Ext.mk₀ biprod.snd).comp ((Abelian.Ext.mk₀ biprod.inr).comp x (zero_add q))
        (zero_add q) := by
  rw [Abelian.Ext.mk₀_comp_mk₀_assoc, Abelian.Ext.mk₀_comp_mk₀_assoc, ← Abelian.Ext.add_comp,
    ← Abelian.Ext.mk₀_add, biprod.total, Abelian.Ext.mk₀_id_comp]

/-- A class on a union that vanishes on both open sets comes from a class on the intersection. -/
theorem exists_delta_eq (ξ : Coh (A ⊔ B) M (q + 1)) (hA : restrict le_sup_left ξ = 0)
    (hB : restrict le_sup_right ξ = 0) : ∃ η : Coh (A ⊓ B) M q, delta η = ξ := by
  refine Abelian.Ext.contravariant_sequence_exact₃ (mvComplex_shortExact R A B) M ξ ?_ _
  rw [restrict_def] at hA hB
  rw [biprod_decomp ((Abelian.Ext.mk₀ (mvComplex R A B).g).comp ξ (zero_add (q + 1))),
    Abelian.Ext.mk₀_comp_mk₀_assoc (biprod.inl), Abelian.Ext.mk₀_comp_mk₀_assoc (biprod.inr),
    biprod.inl_desc, biprod.inr_desc, hA, hB, Abelian.Ext.comp_zero, Abelian.Ext.comp_zero,
    add_zero]

private theorem restrict_sub_eq (η₁ : Coh A M q) (η₂ : Coh B M q) :
    restrict (inf_le_left : A ⊓ B ≤ A) η₁ - restrict (inf_le_right : A ⊓ B ≤ B) η₂ =
      (Abelian.Ext.mk₀ (mvComplex R A B).f).comp
        ((Abelian.Ext.mk₀ biprod.fst).comp η₁ (zero_add q) +
          (Abelian.Ext.mk₀ biprod.snd).comp η₂ (zero_add q)) (zero_add q) := by
  rw [Abelian.Ext.comp_add, Abelian.Ext.mk₀_comp_mk₀_assoc, Abelian.Ext.mk₀_comp_mk₀_assoc,
    biprod.lift_fst, biprod.lift_snd, Abelian.Ext.mk₀_neg, Abelian.Ext.neg_comp, restrict_def,
    restrict_def, sub_eq_add_neg]

/-- A class on the intersection with zero image is a difference of classes on both open sets. -/
theorem exists_restrict_sub_eq (η : Coh (A ⊓ B) M q) (h : delta η = 0) :
    ∃ (η₁ : Coh A M q) (η₂ : Coh B M q),
      restrict inf_le_left η₁ - restrict inf_le_right η₂ = η := by
  obtain ⟨x, hx⟩ :=
    Abelian.Ext.contravariant_sequence_exact₁ (mvComplex_shortExact R A B) M η _ h
  refine ⟨(Abelian.Ext.mk₀ biprod.inl).comp x (zero_add q),
    (Abelian.Ext.mk₀ biprod.inr).comp x (zero_add q), ?_⟩
  rw [restrict_sub_eq, ← biprod_decomp, hx]

theorem delta_restrict_sub (η₁ : Coh A M q) (η₂ : Coh B M q) :
    delta (restrict (inf_le_left : A ⊓ B ≤ A) η₁ - restrict (inf_le_right : A ⊓ B ≤ B) η₂) = 0 := by
  rw [restrict_sub_eq, delta]
  exact (mvComplex_shortExact R A B).extClass_comp_assoc _

/-- Classes on two open sets that agree on the intersection come from a class on the union. -/
theorem exists_glue_coh (ξ₁ : Coh A M q) (ξ₂ : Coh B M q)
    (h : restrict (inf_le_left : A ⊓ B ≤ A) ξ₁ = restrict inf_le_right ξ₂) :
    ∃ ξ : Coh (A ⊔ B) M q, restrict le_sup_left ξ = ξ₁ ∧ restrict le_sup_right ξ = ξ₂ := by
  rw [← sub_eq_zero, restrict_sub_eq] at h
  obtain ⟨ξ, hξ⟩ :=
    Abelian.Ext.contravariant_sequence_exact₂ (mvComplex_shortExact R A B) M _ h
  refine ⟨ξ, ?_, ?_⟩
  · have h₁ := congrArg (fun x ↦ (Abelian.Ext.mk₀ biprod.inl).comp x (zero_add q)) hξ
    simp only [Abelian.Ext.mk₀_comp_mk₀_assoc, Abelian.Ext.comp_add, biprod.inl_desc,
      biprod.inl_fst, biprod.inl_snd, Abelian.Ext.mk₀_id_comp, Abelian.Ext.mk₀_zero,
      Abelian.Ext.zero_comp, add_zero] at h₁
    rw [restrict_def]
    exact h₁
  · have h₁ := congrArg (fun x ↦ (Abelian.Ext.mk₀ biprod.inr).comp x (zero_add q)) hξ
    simp only [Abelian.Ext.mk₀_comp_mk₀_assoc, Abelian.Ext.comp_add, biprod.inr_desc,
      biprod.inr_fst, biprod.inr_snd, Abelian.Ext.mk₀_id_comp, Abelian.Ext.mk₀_zero,
      Abelian.Ext.zero_comp, zero_add] at h₁
    rw [restrict_def]
    exact h₁

end MathlibExt.Algebra.Category.ModuleCat.OpenCohomology
