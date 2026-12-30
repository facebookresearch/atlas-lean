/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Lifting morphisms through an exact localization functor

Let `F ⊣ G` be an adjunction between abelian categories with invertible counit and `F` additive and
left exact, and let `P` and `Q` be properties of objects such that `F` sends `P` to `Q`. Suppose
that

* `P` is stable under binary direct sums and contains the kernels of maps between its objects and of
  maps from its objects to `G V` for `V` in `Q`;
* for every object `N` in `P` and every subobject `K` of `N` in `P` such that `F K` is zero, some
  subobject of `N` in `P`, whose inclusion is inverted by `F`, meets `K` trivially.

Then, for all objects `A` and `B` in `P`, every map `F A ⟶ F B` comes from a map to `B` defined on a
subobject of `A` in `P` whose inclusion is inverted by `F`.
-/

@[expose] public section

universe v u u'

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian

variable {C : Type u} {D : Type u'} [Category.{v} C] [Abelian C] [Category.{v} D] [Abelian D]
  (P : ObjectProperty C) (Q : ObjectProperty D) (F : C ⥤ D) (G : D ⥤ C) (adj : F ⊣ G)
  [F.Additive] [PreservesFiniteLimits F]

/-- Let `F ⊣ G` be an adjunction between abelian categories with invertible counit and `F` additive
and left exact. Let `P` and `Q` be properties of objects such that `F` sends `P` to `Q`, such that
`P` is stable under binary direct sums and contains the kernels of maps between its objects and of
maps from its objects to `G V` for `V` in `Q`, and such that every subobject in `P` of an object of
`P` killed by `F` is avoided: some subobject in `P`, whose inclusion is inverted by `F`, meets it
trivially. Then, for all objects `A` and `B` of `P`, every map `φ : F A ⟶ F B` satisfies
`F g = F s ≫ φ` for some monomorphism `s : N ⟶ A` inverted by `F`, with `N` in `P`, and some map
`g : N ⟶ B`. -/
theorem exists_lift_hom_of_avoid [IsIso adj.counit]
    (hbiprod : ∀ {A B : C}, P A → P B → P (A ⊞ B))
    (kernel_adj : ∀ {A : C} {V : D} (m : A ⟶ G.obj V), P A → Q V → P (kernel m))
    (kernel_P : ∀ {A B : C} (f : A ⟶ B), P A → P B → P (kernel f))
    (hF : ∀ A, P A → Q (F.obj A))
    (avoid : ∀ {K N : C} (k : K ⟶ N) [Mono k], P K → P N → IsZero (F.obj K) →
      ∃ (N' : C) (j : N' ⟶ N), P N' ∧ Mono j ∧ IsIso (F.map j) ∧ IsZero (pullback j k))
    {A B : C} (hA : P A) (hB : P B) (φ : F.obj A ⟶ F.obj B) :
    ∃ (N : C) (s : N ⟶ A) (g : N ⟶ B), P N ∧ Mono s ∧ IsIso (F.map s) ∧
      F.map g = F.map s ≫ φ := by
  let m : A ⊞ B ⟶ G.obj (F.obj B) :=
    biprod.fst ≫ adj.homEquiv _ _ φ - biprod.snd ≫ adj.unit.app B
  let N₀ := kernel m
  have hN₀ : P N₀ := kernel_adj m (hbiprod hA hB) (hF B hB)
  let i : N₀ ⟶ A ⊞ B := kernel.ι m
  let s₀ : N₀ ⟶ A := i ≫ biprod.fst
  let g₀ : N₀ ⟶ B := i ≫ biprod.snd
  have key : ∀ {T : C} (a : T ⟶ A) (b : T ⟶ B),
      biprod.lift a b ≫ m = 0 ↔ F.map b = F.map a ≫ φ := by
    intro T a b
    have h1 : biprod.lift a b ≫ m =
        adj.homEquiv _ _ (F.map a ≫ φ) - adj.homEquiv _ _ (F.map b) := by
      rw [Adjunction.homEquiv_naturality_left]
      simp [m, Preadditive.comp_sub, Adjunction.homEquiv_unit]
    rw [h1, sub_eq_zero, (adj.homEquiv _ _).apply_eq_iff_eq, eq_comm]
  have h₀ : F.map g₀ = F.map s₀ ≫ φ := by
    rw [← key]
    have : biprod.lift s₀ g₀ = i := by ext <;> simp [s₀, g₀]
    rw [this]; exact kernel.condition m
  -- `F s₀` is invertible: its inverse is the graph of `φ`.
  have hs₀ : IsIso (F.map s₀) := by
    have hm : F.map m ≫ adj.counit.app (F.obj B) =
        F.map biprod.fst ≫ φ - F.map biprod.snd := by
      simp [m, Adjunction.homEquiv_unit, Functor.map_sub, Preadditive.sub_comp]
    let gr : F.obj A ⟶ F.obj (A ⊞ B) := F.map biprod.inl + φ ≫ F.map biprod.inr
    have e1 : gr ≫ F.map biprod.fst = 𝟙 _ := by
      simp [gr, ← Functor.map_comp]
    have e2 : gr ≫ F.map biprod.snd = φ := by
      simp [gr, ← Functor.map_comp]
    have hgr : gr ≫ F.map m = 0 := by
      rw [← cancel_mono (adj.counit.app (F.obj B)), Category.assoc, hm, Preadditive.comp_sub,
        reassoc_of% e1, e2, sub_self, zero_comp]
    let hker : IsLimit (KernelFork.ofι (F.map i) (by rw [← F.map_comp, kernel.condition,
        F.map_zero]) : KernelFork (F.map m)) := KernelFork.mapIsLimit _ (kernelIsKernel m) F
    obtain ⟨t, ht⟩ := KernelFork.IsLimit.lift' hker gr hgr
    have ht' : t ≫ F.map i = gr := ht
    have hmono : Mono (F.map i) := inferInstance
    refine ⟨t, ?_, ?_⟩
    · rw [← cancel_mono (F.map i), Category.assoc, ht', Category.id_comp]
      have : 𝟙 (F.obj (A ⊞ B)) = F.map biprod.fst ≫ F.map biprod.inl +
          F.map biprod.snd ≫ F.map biprod.inr := by
        rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
      rw [← Category.comp_id (F.map i), this]
      simp only [gr, Preadditive.comp_add, ← Category.assoc]
      rw [← F.map_comp i biprod.fst, ← F.map_comp i biprod.snd]
      change F.map s₀ ≫ F.map biprod.inl + (F.map s₀ ≫ φ) ≫ F.map biprod.inr =
        F.map s₀ ≫ F.map biprod.inl + F.map g₀ ≫ F.map biprod.inr
      rw [h₀]
    · change t ≫ F.map (i ≫ biprod.fst) = _
      rw [show F.map (i ≫ biprod.fst) = F.map i ≫ F.map biprod.fst from F.map_comp _ _,
        ← Category.assoc, ht', e1]
  -- Make `s₀` a monomorphism by avoiding its kernel.
  have hK : IsZero (F.obj (kernel s₀)) := by
    have : F.map (kernel.ι s₀) = 0 := by
      rw [← cancel_mono (F.map s₀), ← F.map_comp, kernel.condition, F.map_zero, zero_comp]
    exact (IsZero.iff_id_eq_zero _).mpr (by
      rw [← cancel_mono (F.map (kernel.ι s₀)), this, comp_zero, comp_zero])
  obtain ⟨N, j, hN, hj, hFj, hz⟩ := avoid (kernel.ι s₀) (kernel_P s₀ hN₀ hA) hN₀ hK
  refine ⟨N, j ≫ s₀, j ≫ g₀, hN, ?_, ?_, ?_⟩
  · refine Preadditive.mono_of_cancel_zero _ fun {T} t ht => ?_
    have h1 : (t ≫ j) ≫ s₀ = 0 := by rw [Category.assoc, ht]
    have h2 : t ≫ j = kernel.lift s₀ (t ≫ j) h1 ≫ kernel.ι s₀ := (kernel.lift_ι _ _ _).symm
    have h3 : pullback.lift t (kernel.lift s₀ (t ≫ j) h1) h2 = 0 := hz.eq_of_tgt _ _
    rw [← pullback.lift_fst t _ h2, h3, zero_comp]
  · rw [show F.map (j ≫ s₀) = F.map j ≫ F.map s₀ from F.map_comp _ _]
    infer_instance
  · rw [show F.map (j ≫ g₀) = F.map j ≫ F.map g₀ from F.map_comp _ _,
      show F.map (j ≫ s₀) = F.map j ≫ F.map s₀ from F.map_comp _ _, h₀, Category.assoc]

end CategoryTheory.Abelian
