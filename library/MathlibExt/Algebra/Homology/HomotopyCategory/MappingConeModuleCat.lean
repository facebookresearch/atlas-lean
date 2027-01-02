/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import MathlibExt.CategoryTheory.DGSource.LinearHomComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import MathlibExt.Algebra.Homology.QuasiIsoElements

/-!
# Quasi-isomorphisms of complexes of modules, on elements

A map of cochain complexes is a quasi-isomorphism exactly when its mapping cone is acyclic. For
complexes of modules this gives criteria on elements for acyclicity and for quasi-isomorphisms.
Precomposition with a quasi-isomorphism is a quasi-isomorphism on the linear Hom complexes into a
K-injective complex.

These statements are derived here from Mathlib's mapping cones and K-injective complexes.
-/

public section

open CategoryTheory CochainComplex CochainComplex.HomComplex

namespace CochainComplex

universe u v

variable {k : Type u} [Ring k] {A B : CochainComplex (ModuleCat.{v} k) ℤ}

/-- A complex of modules is acyclic exactly when every cocycle is a coboundary. -/
theorem acyclic_iff_exists_d_eq (L : CochainComplex (ModuleCat.{v} k) ℤ) :
    L.Acyclic ↔ ∀ (i j l : ℤ) (_ : i + 1 = j) (_ : j + 1 = l)
      (v : L.X j), L.d j l v = 0 → ∃ u : L.X i, L.d i j u = v := by
  constructor
  · intro H i j l hi hj v hv
    have := (L.exactAt_iff' i j l (by simp; omega) (by simp; omega)).1 (H j)
    exact (ShortComplex.moduleCat_exact_iff _).1 this v hv
  · intro H j
    rw [L.exactAt_iff' (j - 1) j (j + 1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
    exact H _ _ _ (by omega) rfl

/-- A map of complexes in an abelian category is a quasi-isomorphism exactly when its mapping
cone is acyclic. -/
theorem quasiIso_iff_acyclic_mappingCone {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) : QuasiIso φ ↔ (mappingCone φ).Acyclic := by
  have e := (HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished
    _ (HomotopyCategory.mappingCone_triangleh_distinguished φ)
  rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at e
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff φ).symm.trans
    (e.trans (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _))

/-- A map of complexes of modules is a quasi-isomorphism exactly when every cocycle whose image
is a coboundary is a coboundary, and every cocycle of the target is the image of a cocycle up to
a coboundary. -/
theorem quasiIso_iff_exists (φ : A ⟶ B) : QuasiIso φ ↔ ∀ (i j l : ℤ) (_ : i + 1 = j)
    (_ : j + 1 = l), (∀ (a : A.X j), A.d j l a = 0 → ∀ b : B.X i, B.d i j b = φ.f j a →
      ∃ a' : A.X i, A.d i j a' = a) ∧
    (∀ b : B.X j, B.d j l b = 0 → ∃ (a : A.X j) (b' : B.X i), A.d j l a = 0 ∧
      φ.f j a = b + B.d i j b') := by
  rw [quasiIso_iff]
  constructor
  · intro h i j l hi hj
    obtain ⟨hinj, hsurj⟩ := (HomologicalComplex.moduleCat_quasiIsoAt_iff φ i j l
      ((ComplexShape.up ℤ).prev_eq' hi) ((ComplexShape.up ℤ).next_eq' hj)).1 (h j)
    refine ⟨hinj, fun b hb => ?_⟩
    obtain ⟨a, w, ha, hw⟩ := hsurj b hb
    exact ⟨a, -w, ha, by rw [map_neg, ← hw, add_neg_cancel_right]⟩
  · intro h j
    rw [HomologicalComplex.moduleCat_quasiIsoAt_iff φ (j - 1) j (j + 1) (by simp) (by simp)]
    obtain ⟨hinj, hsurj⟩ := h (j - 1) j (j + 1) (sub_add_cancel j 1) rfl
    refine ⟨hinj, fun b hb => ?_⟩
    obtain ⟨a, w, ha, hw⟩ := hsurj b hb
    exact ⟨a, -w, ha, by rw [hw, map_neg, add_neg_cancel_right]⟩

/-- For a K-injective complex `W`, precomposition with a quasi-isomorphism `φ` is a
quasi-isomorphism `Hom(B, W) ⟶ Hom(A, W)`. -/
theorem quasiIso_linearHomComplexPrecomp {k : Type v} [CommRing k]
    {A B : CochainComplex (ModuleCat.{v} k) ℤ} (φ : A ⟶ B) [QuasiIso φ]
    (W : CochainComplex (ModuleCat.{v} k) ℤ) [W.IsKInjective] :
    QuasiIso (MathlibExt.DGSource.linearHomComplexPrecomp k φ W) := by
  have hcone := (quasiIso_iff_acyclic_mappingCone φ).1 inferInstance
  have hp (n : ℤ) (z : Cochain B W n) :
      ((MathlibExt.DGSource.linearHomComplexPrecomp k φ W).f n z : Cochain A W n) =
        (Cochain.ofHom φ).comp z (zero_add n) :=
    MathlibExt.DGSource.linearHomComplexPrecomp_f_apply φ W n z
  rw [quasiIso_iff_exists]
  intro i j l hi hj
  constructor
  · intro (α : Cochain B W j) hα (β : Cochain A W i) hβ
    change δ j l α = 0 at hα
    rw [hp] at hβ
    change δ i j β = _ at hβ
    let z : Cochain (mappingCone φ) W j := mappingCone.descCochain φ (j.negOnePow • β) α hi
    have hz : δ j l z = 0 := by
      have hs : l.negOnePow = -j.negOnePow := by rw [← hj, Int.negOnePow_succ]
      rw [mappingCone.δ_descCochain φ _ _ hi l hj, hα, Cochain.comp_zero, add_zero, δ_units_smul,
        hβ, hs]
      simp
    obtain ⟨γ, hγ⟩ := IsKInjective.eq_δ_of_cocycle (Cocycle.mk z l hj hz) hcone i hi
    refine ⟨((Cochain.ofHom (mappingCone.inr φ)).comp γ (zero_add i) : Cochain B W i), ?_⟩
    change δ i j ((Cochain.ofHom (mappingCone.inr φ)).comp γ (zero_add i)) = α
    rw [δ_ofHom_comp, hγ]
    exact mappingCone.inr_descCochain φ _ _ hi
  · intro (b : Cochain A W j) hb
    change δ j l b = 0 at hb
    let z : Cochain (mappingCone φ) W l := mappingCone.descCochain φ b 0 hj
    obtain ⟨n, hn⟩ : ∃ n, l + 1 = n := ⟨l + 1, rfl⟩
    have hz : δ l n z = 0 := by
      rw [mappingCone.δ_descCochain φ _ _ hj n hn, hb]
      simp
    obtain ⟨γ, hγ⟩ := IsKInjective.eq_δ_of_cocycle (Cocycle.mk z n hn hz) hcone j hj
    let a₀ : Cochain B W j := (Cochain.ofHom (mappingCone.inr φ)).comp γ (zero_add j)
    let c : Cochain A W i := (mappingCone.inl φ).comp γ (by omega)
    have ha₀ : δ j l a₀ = 0 := by
      rw [δ_ofHom_comp, hγ]
      exact mappingCone.inr_descCochain φ _ _ hj
    have hc : δ i j c = b + j.negOnePow • (Cochain.ofHom φ).comp a₀ (zero_add j) := by
      rw [δ_comp (mappingCone.inl φ) γ (by omega) 0 l j hi (by omega) hj, hγ, mappingCone.δ_inl,
        Cochain.ofHom_comp, Cochain.comp_assoc_of_second_is_zero_cochain]
      congr 1
      exact mappingCone.inl_descCochain φ _ _ hj
    refine ⟨(-(j.negOnePow • a₀) : Cochain B W j), (-c : Cochain A W i), ?_, ?_⟩
    · change δ j l (-(j.negOnePow • a₀)) = 0
      rw [δ_neg, δ_units_smul, ha₀, smul_zero, neg_zero]
    · rw [hp]
      change _ = b + δ i j (-c)
      rw [δ_neg, hc, Cochain.comp_neg, Cochain.comp_units_smul]
      abel

end CochainComplex
