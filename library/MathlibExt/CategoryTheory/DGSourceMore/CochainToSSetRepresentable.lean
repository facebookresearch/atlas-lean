/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGSourceMore.CochainToSSet
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import MathlibExt.CategoryTheory.DGSourceMore.CochainToSSetFibration
import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject

/-!
# Representability of the simplices attached to cochain complexes

Let `F` be a contravariant functor from a category with finite products to cochain complexes of
modules. If the cocycles of degree zero of `F` and the terms of `F` in negative degrees are
representable, then for every `Δ` the simplices of degree `Δ` of the simplicial sets attached to `F`
by `MathlibExt.DGSource.cochainToSSet` are representable
(`MathlibExt.DGSource.exists_universal_cochainToSSet`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory Opposite Simplicial Limits
open AlgebraicTopology.DoldKan SimplicialObject ComplexShape HomologicalComplex

universe u w

namespace MathlibExt.DGSource
variable {k : Type u} [CommRing k]

lemma truncLE'ToX_zero_lift (K : CochainComplex (ModuleCat.{u} k) ℤ) (c : K.X (-((0 : ℕ) : ℤ)))
    (hc : K.d (-((0 : ℕ) : ℤ)) 1 c = 0) : ∃ c', K.truncLE'ToX 0 c' = c := by
  have hb : embeddingDownNat.BoundaryLE 0 := (boundaryLE_embeddingDownNat_iff 0).2 rfl
  let φ : ModuleCat.of k k ⟶ K.X (-((0 : ℕ) : ℤ)) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ c)
  have hφ : φ ≫ K.d (-((0 : ℕ) : ℤ)) 1 = 0 := by
    ext
    change K.d (-((0 : ℕ) : ℤ)) 1 ((1 : k) • c) = 0
    rw [one_smul, hc]
  refine ⟨(K.truncLE'XIsoCycles embeddingDownNat (embeddingDownNat_f 0) hb).inv
    (K.liftCycles φ 1 (by simp) hφ (1 : k)), ?_⟩
  rw [CochainComplex.truncLE'ToX_def,
    K.truncLE'ToRestriction_f_eq_iso_hom_iCycles_iso_inv embeddingDownNat (embeddingDownNat_f 0) hb]
  simp only [← ConcreteCategory.comp_apply, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, liftCycles_i]
  change (1 : k) • c = c
  rw [one_smul]

section
variable (C : ChainComplex (ModuleCat.{u} k) ℕ) (Δ : SimplexCategoryᵒᵖ)

private lemma Γ₀_πSummand_sum (c : ∀ a : Splitting.IndexSet Δ, C.X a.1.unop.len)
    (b : Splitting.IndexSet Δ) :
    (Γ₀.splitting C).πSummand b
      (∑ a : Splitting.IndexSet Δ, ((Γ₀.splitting C).cofan Δ).inj a (c a)) = c b := by
  rw [map_sum, Finset.sum_eq_single b]
  · exact ConcreteCategory.congr_hom ((Γ₀.splitting C).cofan_inj_πSummand_eq_id b) (c b)
  · intro a _ hab
    exact ConcreteCategory.congr_hom ((Γ₀.splitting C).cofan_inj_πSummand_eq_zero a b hab.symm)
      (c a)
  · intro h; exact absurd (Finset.mem_univ b) h

variable {C}

private lemma Γ₀_map_sum {C' : ChainComplex (ModuleCat.{u} k) ℕ} (φ : C ⟶ C')
    (c : ∀ a : Splitting.IndexSet Δ, C.X a.1.unop.len) :
    (Γ₀.map φ).app Δ (∑ a : Splitting.IndexSet Δ, ((Γ₀.splitting C).cofan Δ).inj a (c a)) =
      ∑ a : Splitting.IndexSet Δ, ((Γ₀.splitting C').cofan Δ).inj a (φ.f _ (c a)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact ConcreteCategory.congr_hom ((Γ₀.splitting C).ι_desc Δ
    (fun a => φ.f a.1.unop.len ≫ ((Γ₀.splitting C').cofan _).inj a) a) (c a)

end

/- Let `F` be a contravariant functor from a category `D` with finite products to cochain complexes
of modules. Assume that there is a universal cocycle of degree zero, and a universal element of
degree `-n` for every `n > 0`: every such element of `F y` is the image of the universal one under a
unique morphism of `D`. Then for every `Δ` there is a universal simplex of degree `Δ` of the
simplicial sets attached to the cochain complexes `F y`. -/
theorem exists_universal_cochainToSSet {D : Type w} [Category.{u} D] [HasFiniteProducts D]
    (F : Dᵒᵖ ⥤ CochainComplex (ModuleCat.{u} k) ℤ)
    (h₀ : ∃ (r : D) (ω : (F.obj (op r)).X (-((0 : ℕ) : ℤ))),
      (F.obj (op r)).d (-((0 : ℕ) : ℤ)) 1 ω = 0 ∧
        ∀ (y : D) (c : (F.obj (op y)).X (-((0 : ℕ) : ℤ))),
          (F.obj (op y)).d (-((0 : ℕ) : ℤ)) 1 c = 0 → ∃! f : y ⟶ r, (F.map f.op).f _ ω = c)
    (h : ∀ n : ℕ, 0 < n → ∃ (r : D) (ω : (F.obj (op r)).X (-(n : ℤ))),
      ∀ (y : D) (c : (F.obj (op y)).X (-(n : ℤ))), ∃! f : y ⟶ r, (F.map f.op).f _ ω = c)
    (Δ : SimplexCategoryᵒᵖ) : ∃ (r : D) (ω : ((cochainToSSet k).obj (F.obj (op r))).obj Δ),
      ∀ (y : D) (c : ((cochainToSSet k).obj (F.obj (op y))).obj Δ),
        ∃! f : y ⟶ r, ((cochainToSSet k).map (F.map f.op)).app Δ ω = c := by
  rw [cochainToSSet_eq]
  let τ (y : D) := (F.obj (op y)).truncLE' embeddingDownNat
  let τm {y r : D} (f : y ⟶ r) : τ r ⟶ τ y := truncLE'Map (F.map f.op) embeddingDownNat
  have hτ {y r : D} (f : y ⟶ r) (n : ℕ) (c : (τ r).X n) :
      (F.obj (op y)).truncLE'ToX n ((τm f).f n c) =
        (F.map f.op).f _ ((F.obj (op r)).truncLE'ToX n c) :=
    ConcreteCategory.congr_hom (CochainComplex.truncLE'Map_f_truncLE'ToX (F.map f.op) n) c
  have hinj (y : D) (n : ℕ) : Function.Injective ((F.obj (op y)).truncLE'ToX n) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have h₁ (n : ℕ) : ∃ (r : D) (ω : (τ r).X n),
      ∀ (y : D) (c : (τ y).X n), ∃! f : y ⟶ r, (τm f).f n ω = c := by
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · obtain ⟨r, ω, hω, hr⟩ := h₀
      obtain ⟨ω', rfl⟩ := truncLE'ToX_zero_lift _ ω hω
      refine ⟨r, ω', fun y c => ?_⟩
      obtain ⟨f, hf, hf'⟩ := hr y ((F.obj (op y)).truncLE'ToX 0 c)
        (ConcreteCategory.congr_hom (CochainComplex.truncLE'ToX_zero_d (F.obj (op y)) 1) c)
      exact ⟨f, hinj y 0 ((hτ f 0 ω').trans hf),
        fun f' h' => hf' f' ((hτ f' 0 ω').symm.trans (congrArg _ h'))⟩
    · obtain ⟨r, ω, hr⟩ := h n hn
      have := isIso_truncLE'ToX (F.obj (op r)) n hn
      obtain ⟨ω', rfl⟩ := (ModuleCat.epi_iff_surjective ((F.obj (op r)).truncLE'ToX n)).mp
        inferInstance ω
      refine ⟨r, ω', fun y c => ?_⟩
      obtain ⟨f, hf, hf'⟩ := hr y ((F.obj (op y)).truncLE'ToX n c)
      exact ⟨f, hinj y n ((hτ f n ω').trans hf),
        fun f' h' => hf' f' ((hτ f' n ω').symm.trans (congrArg _ h'))⟩
  choose r ω hω using h₁
  let R (a : Splitting.IndexSet Δ) : D := r a.1.unop.len
  let Ω : (Γ₀.obj (τ (∏ᶜ R))).obj Δ := ∑ a : Splitting.IndexSet Δ,
    ((Γ₀.splitting (τ (∏ᶜ R))).cofan Δ).inj a ((τm (Pi.π R a)).f _ (ω a.1.unop.len))
  have hcomp {y : D} (f : y ⟶ ∏ᶜ R) (a : Splitting.IndexSet Δ) :
      (τm f).f _ ((τm (Pi.π R a)).f _ (ω a.1.unop.len)) =
        (τm (f ≫ Pi.π R a)).f _ (ω a.1.unop.len) := by
    refine hinj y _ ?_
    rw [hτ, hτ, hτ, op_comp, F.map_comp]
    rfl
  have hΩ {y : D} (f : y ⟶ ∏ᶜ R) : (Γ₀.map (τm f)).app Δ Ω = ∑ a : Splitting.IndexSet Δ,
      ((Γ₀.splitting (τ y)).cofan Δ).inj a ((τm (f ≫ Pi.π R a)).f _ (ω a.1.unop.len)) := by
    refine (Γ₀_map_sum Δ (τm f) _).trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [hcomp]
  refine ⟨∏ᶜ R, Ω, fun y c => ?_⟩
  change (Γ₀.obj (τ y)).obj Δ at c
  choose f hf hf' using fun a : Splitting.IndexSet Δ =>
    hω a.1.unop.len y ((Γ₀.splitting (τ y)).πSummand a c)
  dsimp only at hf hf'
  refine ⟨Pi.lift f, ?_, fun g hg => ?_⟩
  · refine (hΩ _).trans (Eq.trans ?_ (Γ₀_obj_eq_sum (τ y) Δ c).symm)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.lift_comp_π, hf]
  · refine Limits.Pi.hom_ext _ _ fun a => ?_
    rw [Pi.lift_comp_π]
    refine hf' a _ ?_
    have hg' : (Γ₀.map (τm g)).app Δ Ω = c := hg
    rw [← hg', hΩ g]
    exact (Γ₀_πSummand_sum (τ y) Δ (fun a => (τm (g ≫ Pi.π R a)).f _ (ω a.1.unop.len)) a).symm

end MathlibExt.DGSource
