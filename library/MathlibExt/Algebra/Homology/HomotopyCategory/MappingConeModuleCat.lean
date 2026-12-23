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
  rw [quasiIso_iff_acyclic_mappingCone, acyclic_iff_exists_d_eq]
  have hf (i j l : ℤ) (h : i + 1 = j) (h' : j + 1 = l) (c : (mappingCone φ).X i) :
      (mappingCone.fst φ).1.v j l h' ((mappingCone φ).d i j c) =
        -A.d j l ((mappingCone.fst φ).1.v i j h c) := by
    have e := congrArg (fun g => g.hom c) (mappingCone.d_fst_v φ i j l h h')
    simpa using! e
  have hs (i j : ℤ) (h : i + 1 = j) (c : (mappingCone φ).X i) :
      (mappingCone.snd φ).v j j (add_zero j) ((mappingCone φ).d i j c) =
        φ.f j ((mappingCone.fst φ).1.v i j h c) +
          B.d i j ((mappingCone.snd φ).v i i (add_zero i) c) := by
    have e := congrArg (fun g => g.hom c) (mappingCone.d_snd_v φ i j h)
    simpa using! e
  have hc (i j : ℤ) (h : i + 1 = j) (a : A.X j) (b : B.X i) : ∃ c : (mappingCone φ).X i,
      (mappingCone.fst φ).1.v i j h c = a ∧ (mappingCone.snd φ).v i i (add_zero i) c = b := by
    refine ⟨(mappingCone.inl φ).v j i (by omega) a + (mappingCone.inr φ).f i b, ?_, ?_⟩
    · have e₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (mappingCone.inl_v_fst_v φ j i h)) a
      have e₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (mappingCone.inr_f_fst_v φ i j h)) b
      rw [map_add]
      exact (congrArg₂ (· + ·) e₁ e₂).trans (add_zero a)
    · have e₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (mappingCone.inl_v_snd_v φ j i (by omega))) a
      have e₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (mappingCone.inr_f_snd_v φ i)) b
      rw [map_add]
      exact (congrArg₂ (· + ·) e₁ e₂).trans (zero_add b)
  have ext (i j : ℤ) (h : i + 1 = j) {c c' : (mappingCone φ).X i}
      (h₁ : (mappingCone.fst φ).1.v i j h c = (mappingCone.fst φ).1.v i j h c')
      (h₂ : (mappingCone.snd φ).v i i (add_zero i) c =
        (mappingCone.snd φ).v i i (add_zero i) c') : c = c' := by
    have e (c : (mappingCone φ).X i) : c = (mappingCone.inl φ).v j i (by omega)
        ((mappingCone.fst φ).1.v i j h c) + (mappingCone.inr φ).f i
          ((mappingCone.snd φ).v i i (add_zero i) c) :=
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (mappingCone.id_X φ i j h)) c).symm
    rw [e c, e c', h₁, h₂]
  constructor
  · intro H i j l hi hj
    constructor
    · intro a ha b hb
      obtain ⟨c, h₁, h₂⟩ := hc i j hi a (-b)
      obtain ⟨m, hm⟩ : ∃ m, m + 1 = i := ⟨i - 1, by omega⟩
      obtain ⟨e, he⟩ := H m i j hm hi c (ext j l hj
        (by rw [hf i j l hi hj, h₁, ha, neg_zero, map_zero])
        (by rw [hs i j hi, h₁, h₂, map_neg, hb, add_neg_cancel, map_zero]))
      refine ⟨-(mappingCone.fst φ).1.v m i hm e, ?_⟩
      rw [map_neg, ← hf m i j hm hi, he, h₁]
    · intro b hb
      obtain ⟨c, h₁, h₂⟩ := hc j l hj 0 b
      obtain ⟨n, hn⟩ : ∃ n, l + 1 = n := ⟨l + 1, rfl⟩
      obtain ⟨e, he⟩ := H i j l hi hj c (ext l n hn
        (by rw [hf j l n hj hn, h₁, map_zero, neg_zero, map_zero])
        (by rw [hs j l hj, h₁, h₂, map_zero, hb, add_zero, map_zero]))
      refine ⟨(mappingCone.fst φ).1.v i j hi e, -(mappingCone.snd φ).v i i (add_zero i) e, ?_, ?_⟩
      · rw [← neg_eq_zero, ← hf i j l hi hj, he, h₁]
      · have := hs i j hi e
        rw [he, h₂] at this
        rw [this, map_neg]
        abel
  · intro H i j l hi hj c hc₀
    obtain ⟨n, hn⟩ : ∃ n, l + 1 = n := ⟨l + 1, rfl⟩
    have h₁ := hf j l n hj hn c
    have h₂ := hs j l hj c
    rw [hc₀, map_zero] at h₁ h₂
    obtain ⟨a, ha⟩ := (H j l n hj hn).1 _ (neg_eq_zero.1 h₁.symm)
      (-(mappingCone.snd φ).v j j (add_zero j) c) (by
        rw [map_neg]
        exact neg_eq_of_add_eq_zero_left h₂.symm)
    obtain ⟨a', b', ha', hb'⟩ := (H i j l hi hj).2
      ((mappingCone.snd φ).v j j (add_zero j) c + φ.f j a) (by
        rw [map_add, ← ConcreteCategory.comp_apply (φ.f j), φ.comm, ConcreteCategory.comp_apply, ha,
          add_comm]
        exact h₂.symm)
    obtain ⟨e, h₃, h₄⟩ := hc i j hi (a' - a) (-b')
    refine ⟨e, ext j l hj ?_ ?_⟩
    · rw [hf i j l hi hj, h₃, map_sub, ha', ha, zero_sub, neg_neg]
    · rw [hs i j hi, h₃, h₄, map_sub, hb', map_neg]
      abel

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
