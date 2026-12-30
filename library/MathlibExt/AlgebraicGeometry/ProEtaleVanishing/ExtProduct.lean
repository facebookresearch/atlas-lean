/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# `Ext` commutes with exact products

Let `C` be an abelian category with enough injectives and `J` a type such that products indexed by
`J` exist in `C` and a product of epimorphisms indexed by `J` is an epimorphism. Then
`Ext^n(A, ∏ⱼ F j) ≃ ∏ⱼ Ext^n(A, F j)` for all `n` (`Ext.bijective_comp_proj_of_isLimit`).
-/

@[expose] public section

universe w' w v u

namespace CategoryTheory.Abelian.Ext

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

-- The map `Ext^n(A, P) → ∏ⱼ Ext^n(A, F j)` given by the projections of a fan.
noncomputable def compProj {J : Type w'} (A : C) {F : J → C} (c : Fan F) (n : ℕ)
    (x : Ext A c.pt n) (j : J) : Ext A (F j) n :=
  x.comp (mk₀ (c.proj j)) (add_zero n)

variable [EnoughInjectives C] {J : Type w'} [HasProductsOfShape J C]
  (hJ : ∀ ⦃F G : J → C⦄ (f : ∀ j, F j ⟶ G j), (∀ j, Epi (f j)) → Epi (Limits.Pi.map f))

include hJ in
-- **`Ext` commutes with exact products**, for the categorical product `∏ᶜ F`.
theorem bijective_compProj (A : C) (n : ℕ) : ∀ F : J → C,
    Function.Bijective (compProj A (Fan.mk (∏ᶜ F) (Pi.π F)) n) := by
  induction n with
  | zero =>
    intro F
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨f, rfl⟩ := (mk₀_bijective _ _).2 x
      obtain ⟨g, rfl⟩ := (mk₀_bijective _ _).2 y
      congr 1
      refine Pi.hom_ext _ _ fun j ↦ ?_
      have h := congrFun hxy j
      simp only [compProj, Fan.mk_pt, mk₀_comp_mk₀] at h
      exact (mk₀_bijective _ _).1 h
    · choose f hf using fun j ↦ (mk₀_bijective _ _).2 (y j)
      refine ⟨mk₀ (Pi.lift f), funext fun j ↦ ?_⟩
      simp only [compProj, Fan.mk_pt, mk₀_comp_mk₀, ← hf]
      congr 1
      exact Limits.limit.lift_π _ _
  | succ n ih =>
    intro F
    let I : J → C := fun j ↦ Injective.under (F j)
    let ι : ∀ j, F j ⟶ I j := fun j ↦ Injective.ι (F j)
    let Q : J → C := fun j ↦ cokernel (ι j)
    let S : ∀ j, ShortComplex C := fun j ↦ ShortComplex.mk (ι j) (cokernel.π (ι j)) (by simp)
    have hS : ∀ j, (S j).ShortExact := fun j ↦
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (ι j))
        mono_f := inferInstanceAs (Mono (ι j))
        epi_g := inferInstanceAs (Epi (cokernel.π (ι j))) }
    have hπ : ∀ {G H : J → C} (f : ∀ j, G j ⟶ H j) (j : J),
        Limits.Pi.map f ≫ Pi.π H j = Pi.π G j ≫ f j := fun f j ↦ by simp
    have hlift : ∀ {W : C} {G : J → C} (f : ∀ j, W ⟶ G j) (j : J),
        Limits.Pi.lift f ≫ Pi.π G j = f j := fun f j ↦ by simp
    let T : ShortComplex C := ShortComplex.mk (Limits.Pi.map ι)
      (Limits.Pi.map fun j ↦ cokernel.π (ι j)) (by
        refine Pi.hom_ext _ _ fun j ↦ ?_
        rw [Category.assoc, hπ, ← Category.assoc, hπ, Category.assoc, cokernel.condition,
          Limits.comp_zero, Limits.zero_comp])
    have hw : ∀ {W : C} (g : W ⟶ ∏ᶜ I), g ≫ T.g = 0 → ∀ j, (g ≫ Pi.π I j) ≫ (S j).g = 0 := by
      intro W g hg j
      have h := congrArg (· ≫ Pi.π Q j) hg
      change (g ≫ Limits.Pi.map fun j ↦ cokernel.π (ι j)) ≫ Pi.π Q j = 0 ≫ Pi.π Q j at h
      rwa [Category.assoc, hπ, ← Category.assoc, Limits.zero_comp] at h
    have hT : T.ShortExact :=
      { exact := by
          have hk : IsLimit (KernelFork.ofι T.f T.zero) := by
            refine KernelFork.IsLimit.ofι _ _
              (fun {W} g hg ↦ Limits.Pi.lift fun j ↦ (hS j).fIsKernel.lift
                (KernelFork.ofι (g ≫ Pi.π I j) (hw g hg j))) ?_ ?_
            · intro W g hg
              refine Pi.hom_ext _ _ fun j ↦ ?_
              change (Limits.Pi.lift _ ≫ Limits.Pi.map ι) ≫ Pi.π I j = _
              rw [Category.assoc, hπ, ← Category.assoc, hlift]
              exact (hS j).fIsKernel.fac (KernelFork.ofι (g ≫ Pi.π I j) (hw g hg j))
                WalkingParallelPair.zero
            · intro W g hg m hm
              refine Pi.hom_ext _ _ fun j ↦ ?_
              have : Mono (S j).f := (hS j).mono_f
              rw [← cancel_mono (S j).f, hlift]
              refine Eq.trans ?_ ((hS j).fIsKernel.fac
                (KernelFork.ofι (g ≫ Pi.π I j) (hw g hg j)) WalkingParallelPair.zero).symm
              change (m ≫ Pi.π F j) ≫ ι j = g ≫ Pi.π I j
              rw [← hm, Category.assoc, ← hπ, ← Category.assoc]
          exact ShortComplex.exact_of_f_is_kernel _ hk
        mono_f := by
          have : ∀ j, Mono (ι j) := fun j ↦ inferInstance
          exact inferInstanceAs (Mono (Limits.Pi.map ι))
        epi_g := hJ (fun j ↦ cokernel.π (ι j)) fun j ↦ inferInstance }
    let p : ∀ j, T ⟶ S j := fun j ↦
      { τ₁ := Pi.π F j
        τ₂ := Pi.π I j
        τ₃ := Pi.π Q j
        comm₁₂ := (hπ ι j).symm
        comm₂₃ := (hπ (fun j ↦ cokernel.π (ι j)) j).symm }
    have hI : ∀ j, Injective (I j) := fun j ↦ inferInstance
    have hPI : Injective (∏ᶜ I) := by
      constructor
      intro X Y g f _
      refine ⟨Limits.Pi.lift fun j ↦ Injective.factorThru (g ≫ Pi.π I j) f, ?_⟩
      refine Pi.hom_ext _ _ fun j ↦ ?_
      simp
    -- compatibility of the connecting maps with the projections
    have hδ : ∀ (q : Ext A (∏ᶜ Q) n) (j : J),
        (q.comp hT.extClass rfl).comp (mk₀ (Pi.π F j)) (add_zero (n + 1)) =
          (q.comp (mk₀ (Pi.π Q j)) (add_zero n)).comp (hS j).extClass rfl := by
      intro q j
      have h := ShortComplex.ShortExact.extClass_naturality hT (hS j) (p j)
      rw [Ext.comp_assoc_of_third_deg_zero]
      rw [Ext.comp_assoc_of_second_deg_zero]
      exact congrArg (fun t ↦ q.comp t rfl) h
    refine ⟨?_, ?_⟩
    · suffices h : ∀ x : Ext A (∏ᶜ F) (n + 1),
          (∀ j, x.comp (mk₀ (Pi.π F j)) (add_zero (n + 1)) = 0) → x = 0 by
        intro x y hxy
        rw [← sub_eq_zero]
        refine h _ fun j ↦ ?_
        have h1 := ((mk₀ (Pi.π F j)).postcomp A (add_zero (n + 1))).map_sub x y
        exact h1.trans (sub_eq_zero.2 (congrFun hxy j))
      intro x hx
      obtain ⟨q, rfl⟩ := covariant_sequence_exact₁ A hT x
        (eq_zero_of_injective (I := ∏ᶜ I) _) rfl
      have h1 : ∀ j, ∃ t : Ext A (I j) n,
          t.comp (mk₀ (S j).g) (add_zero n) = q.comp (mk₀ (Pi.π Q j)) (add_zero n) := fun j ↦
        covariant_sequence_exact₃ A (hS j) _ rfl ((hδ q j).symm.trans (hx j))
      choose t ht using h1
      obtain ⟨t', ht'⟩ := (ih I).2 t
      have h2 : q = t'.comp (mk₀ T.g) (add_zero n) := by
        refine (ih Q).1 (funext fun j ↦ ?_)
        simp only [compProj, Fan.mk_pt]
        have h3 : T.g ≫ Pi.π Q j = Pi.π I j ≫ (S j).g := (p j).comm₂₃.symm
        have h4 := congrFun ht' j
        simp only [compProj, Fan.mk_pt] at h4
        change q.comp (mk₀ (Pi.π Q j)) (add_zero n) =
          (t'.comp (mk₀ T.g) (add_zero n)).comp (mk₀ (Pi.π Q j)) (add_zero n)
        rw [Ext.comp_assoc_of_third_deg_zero, mk₀_comp_mk₀, h3, ← mk₀_comp_mk₀,
          ← Ext.comp_assoc_of_third_deg_zero, ← ht j]
        exact congrArg (fun s ↦ s.comp (mk₀ (S j).g) (add_zero n)) h4.symm
      rw [h2, Ext.comp_assoc_of_second_deg_zero, ShortComplex.ShortExact.comp_extClass,
        Ext.comp_zero]
    · intro y
      have h1 : ∀ j, ∃ q : Ext A (Q j) n, q.comp (hS j).extClass rfl = y j := fun j ↦
        covariant_sequence_exact₁ A (hS j) (y j) (eq_zero_of_injective (I := I j) _) rfl
      choose q hq using h1
      obtain ⟨q', hq'⟩ := (ih Q).2 q
      refine ⟨q'.comp hT.extClass rfl, funext fun j ↦ ?_⟩
      have h2 := congrFun hq' j
      simp only [compProj, Fan.mk_pt] at h2
      refine (hδ q' j).trans ?_
      rw [← hq j]
      exact congrArg (fun s ↦ s.comp (hS j).extClass rfl) h2

include hJ in
-- **`Ext` commutes with exact products.** Let `C` be an abelian category with enough injectives in
-- which products indexed by `J` exist and preserve epimorphisms. If `c` is a product of the objects
-- `F j`, then for every object `A` and every `n` the projections induce a bijection `Ext^n(A, c.pt)
-- ≃ ∏ⱼ Ext^n(A, F j)`.
theorem bijective_compProj_of_isLimit (A : C) (n : ℕ) {F : J → C} (c : Fan F) (hc : IsLimit c) :
    Function.Bijective (compProj A c n) := by
  let e : c.pt ≅ ∏ᶜ F := hc.conePointUniqueUpToIso (productIsProduct F)
  have he : ∀ j, e.hom ≫ Pi.π F j = c.proj j := fun j ↦
    hc.conePointUniqueUpToIso_hom_comp (productIsProduct F) ⟨j⟩
  have hcomp : compProj A c n = compProj A (Fan.mk (∏ᶜ F) (Pi.π F)) n ∘
      fun x ↦ x.comp (mk₀ e.hom) (add_zero n) := by
    funext x j
    simp only [compProj, Function.comp_apply, Fan.mk_pt]
    change _ = (x.comp (mk₀ e.hom) (add_zero n)).comp (mk₀ (Pi.π F j)) (add_zero n)
    rw [Ext.comp_assoc_of_third_deg_zero, mk₀_comp_mk₀, he]
  rw [hcomp]
  refine (bijective_compProj hJ A n F).comp ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have := congrArg (fun z ↦ z.comp (mk₀ e.inv) (add_zero n)) hxy
    simpa [Ext.comp_assoc_of_third_deg_zero] using this
  · exact ⟨y.comp (mk₀ e.inv) (add_zero n), by simp⟩

end CategoryTheory.Abelian.Ext
