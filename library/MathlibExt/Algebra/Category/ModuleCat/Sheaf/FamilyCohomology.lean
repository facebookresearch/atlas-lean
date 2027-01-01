/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.CompactVanishing
public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.OpenMayerVietoris

import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Families of cohomology classes and directed systems of sheaves

Let `P` be a directed system of sheaves of modules on a locally compact Hausdorff space, with
compatible morphisms from all its members to sheaves `M s`, for `s` in an index set. Assume that
these morphisms are jointly injective on sections, that a family of sections of the `M s` comes,
near every compact set, from a section of a member of the system, and that every point has
arbitrarily small compact neighbourhoods near which no `M s` has cohomology of positive degree. Then
in every degree, families of classes of the `M s` come from a member of the system near every
compact set, and a class with zero components vanishes there in a later member.
-/

public section

universe w u

namespace MathlibExt.Algebra.Category.ModuleCat.OpenCohomology

open CategoryTheory TopologicalSpace Opposite Set
open MathlibExt.Algebra.Category.ModuleCat.SectionRestriction

variable {X : TopCat.{u}} {R : TopCat.Sheaf RingCat.{u} X} [HasExt.{w} (SheafOfModules.{u} R)]

theorem VanishesNear.map {K : Set X} {U : Opens X} {M N : SheafOfModules.{u} R} {q : ℕ}
    {ξ : Coh U M q} (h : VanishesNear K ξ) (φ : M ⟶ N) : VanishesNear K (mapCoh φ ξ) := by
  obtain ⟨V, hKV, hV, hξ⟩ := vanishesNear_iff.1 h
  exact vanishesNear_iff.2 ⟨V, hKV, hV, by rw [restrict_mapCoh, hξ, mapCoh_zero]⟩

variable {ι : Type*} [Preorder ι] (P : ι ⥤ SheafOfModules.{u} R) {S : Type*}
  (M : S → SheafOfModules.{u} R) (pr : ∀ i s, P.obj i ⟶ M s)

/-- Near `K`, a family of classes of degree `q` of the sheaves `M s` comes from a class of a member
of the system. -/
private abbrev SurjAt (q : ℕ) (K : Set X) : Prop :=
  ∀ (U : Opens X) (_ : K ⊆ U) (ξ : ∀ s, Coh U (M s) q), ∃ (V : Opens X) (_ : K ⊆ V) (h : V ≤ U)
    (i : ι) (Ξ : Coh V (P.obj i) q), ∀ s, mapCoh (pr i s) Ξ = restrict h (ξ s)

/-- A class of degree `q` of a member of the system with zero components vanishes near `K` in a
later member. -/
private abbrev InjAt (q : ℕ) (K : Set X) : Prop :=
  ∀ (U : Opens X) (_ : K ⊆ U) (i : ι) (Ξ : Coh U (P.obj i) q), (∀ s, mapCoh (pr i s) Ξ = 0) →
    ∃ (j : ι) (h : i ≤ j), VanishesNear K (mapCoh (P.map (homOfLE h)) Ξ)

variable {P M pr}

private theorem mapCoh_pr (hpr : ∀ {i j : ι} (h : i ≤ j) (s : S),
    P.map (homOfLE h) ≫ pr j s = pr i s) {i j : ι} (h : i ≤ j) (s : S) {U : Opens X} {q : ℕ}
    (Ξ : Coh U (P.obj i) q) :
    mapCoh (pr j s) (mapCoh (P.map (homOfLE h)) Ξ) = mapCoh (pr i s) Ξ := by
  rw [mapCoh_mapCoh, hpr]

private theorem mapCoh_trans {i j k : ι} (h : i ≤ j) (h' : j ≤ k) {U : Opens X} {q : ℕ}
    (Ξ : Coh U (P.obj i) q) :
    mapCoh (P.map (homOfLE h')) (mapCoh (P.map (homOfLE h)) Ξ) =
      mapCoh (P.map (homOfLE (h.trans h'))) Ξ := by
  rw [mapCoh_mapCoh, ← P.map_comp]
  rfl

section Induction

variable [IsDirected ι (· ≤ ·)] [T2Space X]
  (hpr : ∀ {i j : ι} (h : i ≤ j) (s : S), P.map (homOfLE h) ≫ pr j s = pr i s)

include hpr

private theorem injAt_union {q : ℕ} (hsurj : ∀ K, IsCompact K → SurjAt P M pr q K)
    (hinj : ∀ K, IsCompact K → InjAt P M pr q K) {K₁ K₂ : Set X} (h₁ : IsCompact K₁)
    (h₂ : IsCompact K₂) {U : Opens X} {i : ι} (Ξ : Coh U (P.obj i) (q + 1))
    (hΞ : ∀ s, mapCoh (pr i s) Ξ = 0)
    (hK₁ : ∃ (j : ι) (h : i ≤ j), VanishesNear K₁ (mapCoh (P.map (homOfLE h)) Ξ))
    (hK₂ : ∃ (j : ι) (h : i ≤ j), VanishesNear K₂ (mapCoh (P.map (homOfLE h)) Ξ)) :
    ∃ (j : ι) (h : i ≤ j), VanishesNear (K₁ ∪ K₂) (mapCoh (P.map (homOfLE h)) Ξ) := by
  obtain ⟨j₁, hj₁, hv₁⟩ := hK₁
  obtain ⟨j₂, hj₂, hv₂⟩ := hK₂
  obtain ⟨j, hj₁', hj₂'⟩ := exists_ge_ge j₁ j₂
  have hij : i ≤ j := hj₁.trans hj₁'
  obtain ⟨V₁, hKV₁, hV₁, hz₁⟩ := vanishesNear_iff.1 (hv₁.map (P.map (homOfLE hj₁')))
  obtain ⟨V₂, hKV₂, hV₂, hz₂⟩ := vanishesNear_iff.1 (hv₂.map (P.map (homOfLE hj₂')))
  rw [mapCoh_trans] at hz₁ hz₂
  -- The class comes from the intersection.
  obtain ⟨H, hH⟩ := exists_delta_eq
    (restrict (sup_le hV₁ hV₂) (mapCoh (P.map (homOfLE hij)) Ξ))
    (by rw [restrict_restrict]; exact hz₁) (by rw [restrict_restrict]; exact hz₂)
  have hH' (s : S) : delta (mapCoh (pr j s) H) = 0 := by
    rw [← mapCoh_delta, hH, ← restrict_mapCoh, mapCoh_pr hpr, hΞ, restrict_zero]
  choose η₁ η₂ hη using fun s ↦ exists_restrict_sub_eq _ (hH' s)
  obtain ⟨W₁, hKW₁, hW₁, k₁, H₁, hH₁⟩ := hsurj K₁ h₁ V₁ hKV₁ η₁
  obtain ⟨W₂, hKW₂, hW₂, k₂, H₂, hH₂⟩ := hsurj K₂ h₂ V₂ hKV₂ η₂
  obtain ⟨k', hk₁, hk₂⟩ := exists_ge_ge k₁ k₂
  obtain ⟨k, hjk, hk'⟩ := exists_ge_ge j k'
  let H₁' := mapCoh (P.map (homOfLE (hk₁.trans hk'))) H₁
  let H₂' := mapCoh (P.map (homOfLE (hk₂.trans hk'))) H₂
  let Θ : Coh (W₁ ⊓ W₂) (P.obj k) q :=
    restrict (inf_le_inf hW₁ hW₂) (mapCoh (P.map (homOfLE hjk)) H) -
      (restrict inf_le_left H₁' - restrict inf_le_right H₂')
  have hΘ (s : S) : mapCoh (pr k s) Θ = 0 := by
    rw [mapCoh_sub, mapCoh_sub, ← restrict_mapCoh, ← restrict_mapCoh, ← restrict_mapCoh,
      mapCoh_pr hpr, mapCoh_pr hpr, mapCoh_pr hpr, hH₁, hH₂, ← hη, restrict_sub,
      restrict_restrict, restrict_restrict, restrict_restrict, restrict_restrict, sub_self]
  obtain ⟨l, hkl, hz⟩ := hinj (K₁ ∩ K₂) (h₁.inter h₂) (W₁ ⊓ W₂)
    (fun x hx ↦ ⟨hKW₁ hx.1, hKW₂ hx.2⟩) k Θ hΘ
  obtain ⟨V, hKV, hV, hz⟩ := vanishesNear_iff.1 hz
  obtain ⟨A, B, hA, hB, hAW, hBW, hAB⟩ := exists_opens_inf_le h₁ h₂ W₁ W₂ V hKW₁ hKW₂ hKV
  refine ⟨l, hij.trans (hjk.trans hkl), vanishesNear_iff.2 ⟨A ⊔ B,
    union_subset_union hA hB, sup_le (hAW.trans (hW₁.trans hV₁)) (hBW.trans (hW₂.trans hV₂)), ?_⟩⟩
  have hz' : restrict (inf_le_inf (hAW.trans hW₁) (hBW.trans hW₂))
      (mapCoh (P.map (homOfLE (hjk.trans hkl))) H) =
      restrict (inf_le_left : A ⊓ B ≤ A) (restrict hAW (mapCoh (P.map (homOfLE hkl)) H₁')) -
        restrict (inf_le_right : A ⊓ B ≤ B)
          (restrict hBW (mapCoh (P.map (homOfLE hkl)) H₂')) := by
    have h := congrArg (restrict hAB) hz
    rw [restrict_zero, restrict_restrict, restrict_mapCoh, restrict_sub, mapCoh_sub, sub_eq_zero,
      restrict_sub, mapCoh_sub, restrict_restrict, restrict_restrict, restrict_restrict,
      ← restrict_mapCoh, mapCoh_trans, ← restrict_mapCoh, ← restrict_mapCoh] at h
    rw [restrict_restrict, restrict_restrict]
    exact h
  have hfin := congrArg (fun x ↦ delta (A := A) (B := B) x) hz'
  rw [delta_restrict_sub, ← restrict_delta (hAW.trans hW₁) (hBW.trans hW₂), ← mapCoh_delta, hH,
    ← restrict_mapCoh, restrict_restrict, mapCoh_trans] at hfin
  exact hfin

private theorem injAt_succ [LocallyCompactSpace X] {q : ℕ}
    (hsurj : ∀ K, IsCompact K → SurjAt P M pr q K)
    (hinj : ∀ K, IsCompact K → InjAt P M pr q K) (K : Set X) (hK : IsCompact K) :
    InjAt P M pr (q + 1) K := by
  intro U hKU i Ξ hΞ
  obtain ⟨L, -, hKL, j, h, hL⟩ : ∃ L : Set X, IsCompact L ∧ K ⊆ L ∧
      ∃ (j : ι) (h : i ≤ j), VanishesNear L (mapCoh (P.map (homOfLE h)) Ξ) := by
    refine hK.induction_on (p := fun s ↦ ∃ L : Set X, IsCompact L ∧ s ⊆ L ∧
      ∃ (j : ι) (h : i ≤ j), VanishesNear L (mapCoh (P.map (homOfLE h)) Ξ)) ?_ ?_ ?_ ?_
    · exact ⟨∅, isCompact_empty, subset_rfl, i, le_rfl,
        vanishesNear_iff.2 ⟨⊥, empty_subset _, bot_le, coh_bot_eq_zero _ _ _⟩⟩
    · rintro s t hst ⟨L, hL, htL, h'⟩
      exact ⟨L, hL, hst.trans htL, h'⟩
    · rintro s t ⟨L₁, hL₁, hsL, h₁⟩ ⟨L₂, hL₂, htL, h₂⟩
      exact ⟨L₁ ∪ L₂, hL₁.union hL₂, union_subset_union hsL htL,
        injAt_union hpr hsurj hinj hL₁ hL₂ Ξ hΞ h₁ h₂⟩
    · intro x hx
      obtain ⟨V, hxV, hV, hξ⟩ := exists_restrict_eq_zero q (mapCoh (P.map (homOfLE le_rfl)) Ξ) x
        (hKU hx)
      obtain ⟨L, hL, hxL, hLV⟩ := exists_compact_subset V.2 hxV
      exact ⟨L, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hxL), L, hL, subset_rfl,
        i, le_rfl, vanishesNear_iff.2 ⟨V, hLV, hV, hξ⟩⟩
  exact ⟨j, h, hL.mono hKL⟩

private theorem surjAt_union {q : ℕ} (hsurj : ∀ K, IsCompact K → SurjAt P M pr q K)
    (hinj : ∀ K, IsCompact K → InjAt P M pr (q + 1) K) {K₁ K₂ : Set X} (h₁ : IsCompact K₁)
    (h₂ : IsCompact K₂) {U : Opens X} (ξ : ∀ s, Coh U (M s) (q + 1))
    (hK₁ : ∃ (V : Opens X) (_ : K₁ ⊆ V) (h : V ≤ U) (i : ι) (Ξ : Coh V (P.obj i) (q + 1)),
      ∀ s, mapCoh (pr i s) Ξ = restrict h (ξ s))
    (hK₂ : ∃ (V : Opens X) (_ : K₂ ⊆ V) (h : V ≤ U) (i : ι) (Ξ : Coh V (P.obj i) (q + 1)),
      ∀ s, mapCoh (pr i s) Ξ = restrict h (ξ s)) :
    ∃ (V : Opens X) (_ : K₁ ∪ K₂ ⊆ V) (h : V ≤ U) (i : ι) (Ξ : Coh V (P.obj i) (q + 1)),
      ∀ s, mapCoh (pr i s) Ξ = restrict h (ξ s) := by
  obtain ⟨V₁, hKV₁, hV₁, i₁, Ξ₁, hΞ₁⟩ := hK₁
  obtain ⟨V₂, hKV₂, hV₂, i₂, Ξ₂, hΞ₂⟩ := hK₂
  obtain ⟨i, hi₁, hi₂⟩ := exists_ge_ge i₁ i₂
  let Θ : Coh (V₁ ⊓ V₂) (P.obj i) (q + 1) :=
    restrict inf_le_left (mapCoh (P.map (homOfLE hi₁)) Ξ₁) -
      restrict inf_le_right (mapCoh (P.map (homOfLE hi₂)) Ξ₂)
  have hΘ (s : S) : mapCoh (pr i s) Θ = 0 := by
    rw [mapCoh_sub, ← restrict_mapCoh, ← restrict_mapCoh, mapCoh_pr hpr, mapCoh_pr hpr, hΞ₁, hΞ₂,
      restrict_restrict, restrict_restrict, sub_self]
  -- The two lifts agree near the intersection in a later member, and can be glued.
  obtain ⟨j, hij, hz⟩ := hinj (K₁ ∩ K₂) (h₁.inter h₂) (V₁ ⊓ V₂)
    (fun x hx ↦ ⟨hKV₁ hx.1, hKV₂ hx.2⟩) i Θ hΘ
  obtain ⟨V, hKV, hV, hz⟩ := vanishesNear_iff.1 hz
  obtain ⟨A, B, hA, hB, hAV, hBV, hAB⟩ := exists_opens_inf_le h₁ h₂ V₁ V₂ V hKV₁ hKV₂ hKV
  obtain ⟨Ψ, hΨ₁, hΨ₂⟩ := exists_glue_coh
    (restrict hAV (mapCoh (P.map (homOfLE (hi₁.trans hij))) Ξ₁))
    (restrict hBV (mapCoh (P.map (homOfLE (hi₂.trans hij))) Ξ₂)) (by
      have h := congrArg (restrict hAB) hz
      rw [restrict_zero, restrict_restrict, restrict_mapCoh, restrict_sub, mapCoh_sub, sub_eq_zero,
        restrict_restrict, restrict_restrict, ← restrict_mapCoh, ← restrict_mapCoh, mapCoh_trans,
        mapCoh_trans] at h
      rw [restrict_restrict, restrict_restrict]
      exact h)
  have hABU : A ⊔ B ≤ U := sup_le (hAV.trans hV₁) (hBV.trans hV₂)
  -- The remaining differences come from classes of one degree less on the intersection.
  have hD (s : S) : ∃ η : Coh (A ⊓ B) (M s) q,
      delta η = mapCoh (pr j s) Ψ - restrict hABU (ξ s) := by
    refine exists_delta_eq _ ?_ ?_
    · rw [restrict_sub, restrict_mapCoh, hΨ₁, ← restrict_mapCoh, mapCoh_pr hpr, hΞ₁,
        restrict_restrict, restrict_restrict, sub_self]
    · rw [restrict_sub, restrict_mapCoh, hΨ₂, ← restrict_mapCoh, mapCoh_pr hpr, hΞ₂,
        restrict_restrict, restrict_restrict, sub_self]
  choose η hη using hD
  obtain ⟨V', hKV', hV', k, H, hH⟩ := hsurj (K₁ ∩ K₂) (h₁.inter h₂) (A ⊓ B)
    (fun x hx ↦ ⟨hA hx.1, hB hx.2⟩) η
  obtain ⟨A', B', hA', hB', hAA, hBB, hAB'⟩ := exists_opens_inf_le h₁ h₂ A B V' hA hB hKV'
  obtain ⟨l, hjl, hkl⟩ := exists_ge_ge j k
  refine ⟨A' ⊔ B', union_subset_union hA' hB', (sup_le_sup hAA hBB).trans hABU, l,
    restrict (sup_le_sup hAA hBB) (mapCoh (P.map (homOfLE hjl)) Ψ) -
      delta (restrict hAB' (mapCoh (P.map (homOfLE hkl)) H)), fun s ↦ ?_⟩
  rw [mapCoh_sub, ← restrict_mapCoh, mapCoh_pr hpr, mapCoh_delta, ← restrict_mapCoh,
    mapCoh_pr hpr, hH, restrict_restrict, ← restrict_delta hAA hBB, hη, restrict_sub,
    restrict_restrict, sub_sub_cancel]

private theorem surjAt_succ [LocallyCompactSpace X] [Nonempty ι] {q : ℕ}
    (hloc : ∀ (x : X) (U : Opens X), x ∈ U → ∃ L ∈ nhds x, IsCompact L ∧ L ⊆ U ∧
      ∀ s, AcyclicNear L (M s) (q + 1))
    (hsurj : ∀ K, IsCompact K → SurjAt P M pr q K)
    (hinj : ∀ K, IsCompact K → InjAt P M pr (q + 1) K) (K : Set X) (hK : IsCompact K) :
    SurjAt P M pr (q + 1) K := by
  intro U hKU ξ
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨L, -, hKL, V, hLV, h⟩ : ∃ L : Set X, IsCompact L ∧ K ⊆ L ∧
      ∃ (V : Opens X) (_ : L ⊆ V) (h : V ≤ U) (i : ι) (Ξ : Coh V (P.obj i) (q + 1)),
        ∀ s, mapCoh (pr i s) Ξ = restrict h (ξ s) := by
    refine hK.induction_on (p := fun s ↦ ∃ L : Set X, IsCompact L ∧ s ⊆ L ∧
      ∃ (V : Opens X) (_ : L ⊆ V) (h : V ≤ U) (i : ι) (Ξ : Coh V (P.obj i) (q + 1)),
        ∀ s, mapCoh (pr i s) Ξ = restrict h (ξ s)) ?_ ?_ ?_ ?_
    · exact ⟨∅, isCompact_empty, subset_rfl, ⊥, empty_subset _, bot_le, i₀, 0, fun s ↦ by
        rw [coh_bot_eq_zero _ _ (restrict bot_le (ξ s)), mapCoh_zero]⟩
    · rintro s t hst ⟨L, hL, htL, h'⟩
      exact ⟨L, hL, hst.trans htL, h'⟩
    · rintro s t ⟨L₁, hL₁, hsL, h₁⟩ ⟨L₂, hL₂, htL, h₂⟩
      exact ⟨L₁ ∪ L₂, hL₁.union hL₂, union_subset_union hsL htL,
        surjAt_union hpr hsurj hinj hL₁ hL₂ ξ h₁ h₂⟩
    · intro x hx
      obtain ⟨L, hxL, -, hLU, hacyc⟩ := hloc x U (hKU hx)
      let V : Opens X := ⟨interior L, isOpen_interior⟩
      have hVL : (V : Set X) ⊆ L := interior_subset
      obtain ⟨L', hL', hxL', hLV'⟩ := exists_compact_subset V.2 (mem_interior_iff_mem_nhds.2 hxL)
      refine ⟨L', mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hxL'), L', hL',
        subset_rfl, V, hLV', hVL.trans hLU, i₀, 0, fun s ↦ ?_⟩
      obtain ⟨W, hLW, hW, hz⟩ := vanishesNear_iff.1 (acyclicNear_iff.1 (hacyc s) U hLU (ξ s))
      have hVW : V ≤ W := hVL.trans hLW
      rw [mapCoh_zero, ← restrict_restrict hW hVW, hz, restrict_zero]
  exact ⟨V, hKL.trans hLV, h⟩

/-- Families of cohomology classes near a compact set come from a member of the system, and a class
with zero components vanishes near the compact set in a later member. -/
theorem family_cohomology [LocallyCompactSpace X] [Nonempty ι]
    (hloc : ∀ (x : X) (U : Opens X) (q : ℕ), x ∈ U → ∃ L ∈ nhds x, IsCompact L ∧ L ⊆ U ∧
      ∀ s, AcyclicNear L (M s) (q + 1))
    (hsurj : ∀ (K : Set X) (_ : IsCompact K) (U : Opens X) (_ : K ⊆ U)
      (t : ∀ s, (M s).val.obj (op U)), ∃ (V : Opens X) (_ : K ⊆ V) (h : V ≤ U) (i : ι)
        (T : (P.obj i).val.obj (op V)), ∀ s, (pr i s).val.app (op V) T = res (M s) h (t s))
    (hinj : ∀ (U : Opens X) (i : ι) (T : (P.obj i).val.obj (op U)),
      (∀ s, (pr i s).val.app (op U) T = 0) → T = 0) (q : ℕ) (K : Set X) (hK : IsCompact K) :
    (∀ (U : Opens X) (_ : K ⊆ U) (ξ : ∀ s, Coh U (M s) q), ∃ (V : Opens X) (_ : K ⊆ V)
      (h : V ≤ U) (i : ι) (Ξ : Coh V (P.obj i) q), ∀ s, mapCoh (pr i s) Ξ = restrict h (ξ s)) ∧
    ∀ (U : Opens X) (_ : K ⊆ U) (i : ι) (Ξ : Coh U (P.obj i) q),
      (∀ s, mapCoh (pr i s) Ξ = 0) →
        ∃ (j : ι) (h : i ≤ j), VanishesNear K (mapCoh (P.map (homOfLE h)) Ξ) := by
  induction q generalizing K with
  | zero =>
    constructor
    · intro U hKU ξ
      choose t ht using fun s ↦ exists_eq_ofSection (ξ s)
      obtain ⟨V, hKV, hV, i, T, hT⟩ := hsurj K hK U hKU t
      refine ⟨V, hKV, hV, i, ofSection T, fun s ↦ ?_⟩
      rw [mapCoh_ofSection, hT, ← ht, restrict_ofSection]
    · intro U hKU i Ξ hΞ
      obtain ⟨T, rfl⟩ := exists_eq_ofSection Ξ
      have hT : T = 0 := hinj U i T fun s ↦ by
        refine ofSection_injective ?_
        rw [← mapCoh_ofSection, hΞ, ofSection_zero]
      refine ⟨i, le_rfl, vanishesNear_iff.2 ⟨U, hKU, le_rfl, ?_⟩⟩
      rw [hT, ofSection_zero, mapCoh_zero, restrict_zero]
  | succ q ih =>
    have h := injAt_succ hpr (fun K hK ↦ (ih K hK).1) (fun K hK ↦ (ih K hK).2)
    exact ⟨surjAt_succ hpr (fun x U ↦ hloc x U q) (fun K hK ↦ (ih K hK).1) h K hK, h K hK⟩

end Induction

end MathlibExt.Algebra.Category.ModuleCat.OpenCohomology
