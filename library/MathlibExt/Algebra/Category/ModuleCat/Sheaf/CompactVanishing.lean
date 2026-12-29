/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.OpenCohomology
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Topology.Order.Compact

/-!
# Vanishing of cohomology near compact sets

A cohomology class with values in a sheaf of modules vanishes near a compact set if it does so near
every level set of a continuous function on the compact set, provided that classes of one degree
less near these level sets split. In a Hausdorff space, cohomology in degrees above `m` vanishes
near any compact set whose points are separated by `m` continuous real functions.
-/

public section

universe w u

namespace MathlibExt.Algebra.Category.ModuleCat.OpenCohomology

open CategoryTheory TopologicalSpace Opposite Set
open MathlibExt.Algebra.Category.ModuleCat.SectionRestriction

variable {X : TopCat.{u}} {R : TopCat.Sheaf RingCat.{u} X} [HasExt.{w} (SheafOfModules.{u} R)]

/-- A cohomology class vanishes near a set if its restriction to an open neighbourhood is zero. -/
def VanishesNear (K : Set X) {U : Opens X} {M : SheafOfModules.{u} R} {q : ℕ} (ξ : Coh U M q) :
    Prop :=
  ∃ (V : Opens X) (_ : K ⊆ V) (h : V ≤ U), restrict h ξ = 0

/-- A sheaf of modules has no cohomology of degree `q` near a set if every class of degree `q` on an
open neighbourhood vanishes near the set. -/
def AcyclicNear (K : Set X) (M : SheafOfModules.{u} R) (q : ℕ) : Prop :=
  ∀ (U : Opens X) (_ : K ⊆ U) (ξ : Coh U M q), VanishesNear K ξ

/-- Classes of degree `q` near `K₁ ∩ K₂` split if each of them is, near `K₁ ∩ K₂`, the difference of
a class near `K₁` and a class near `K₂`. -/
def SplitsNear (K₁ K₂ : Set X) (M : SheafOfModules.{u} R) (q : ℕ) : Prop :=
  ∀ (U : Opens X) (_ : K₁ ∩ K₂ ⊆ U) (η : Coh U M q), ∃ (A B : Opens X) (_ : K₁ ⊆ A) (_ : K₂ ⊆ B)
    (h : A ⊓ B ≤ U) (η₁ : Coh A M q) (η₂ : Coh B M q),
    restrict h η = restrict inf_le_left η₁ - restrict inf_le_right η₂

variable {U : Opens X} {M : SheafOfModules.{u} R} {q : ℕ}

theorem vanishesNear_iff {K : Set X} {ξ : Coh U M q} : VanishesNear K ξ ↔
    ∃ (V : Opens X) (_ : K ⊆ V) (h : V ≤ U), restrict h ξ = 0 := by
  rw [VanishesNear]

theorem acyclicNear_iff {K : Set X} : AcyclicNear K M q ↔
    ∀ (U : Opens X) (_ : K ⊆ U) (ξ : Coh U M q), VanishesNear K ξ := by
  rw [AcyclicNear]

theorem splitsNear_iff {K₁ K₂ : Set X} : SplitsNear K₁ K₂ M q ↔
    ∀ (U : Opens X) (_ : K₁ ∩ K₂ ⊆ U) (η : Coh U M q), ∃ (A B : Opens X) (_ : K₁ ⊆ A)
      (_ : K₂ ⊆ B) (h : A ⊓ B ≤ U) (η₁ : Coh A M q) (η₂ : Coh B M q),
      restrict h η = restrict inf_le_left η₁ - restrict inf_le_right η₂ := by
  rw [SplitsNear]
theorem VanishesNear.mono {K L : Set X} {ξ : Coh U M q} (h : VanishesNear L ξ) (hKL : K ⊆ L) :
    VanishesNear K ξ := by
  obtain ⟨V, hV, hVU, hξ⟩ := h
  exact ⟨V, hKL.trans hV, hVU, hξ⟩

/-- A retract of a sheaf of modules without cohomology near a set has no cohomology near this
set. -/
theorem AcyclicNear.of_retract {K : Set X} {N : SheafOfModules.{u} R} (h : AcyclicNear K N q)
    (i : M ⟶ N) (r : N ⟶ M) (hir : i ≫ r = 𝟙 M) : AcyclicNear K M q := by
  intro U hU ξ
  obtain ⟨V, hKV, hV, hξ⟩ := h U hU (mapCoh i ξ)
  refine ⟨V, hKV, hV, ?_⟩
  rw [← mapCoh_id ξ, ← hir, ← mapCoh_mapCoh, restrict_mapCoh, hξ, mapCoh_zero]

/-- Classes near the intersection of two compact sets split if the sheaf of modules has no
cohomology of their degree near this intersection. -/
theorem AcyclicNear.splitsNear [T2Space X] {K₁ K₂ : Set X} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (h : AcyclicNear (K₁ ∩ K₂) M q) : SplitsNear K₁ K₂ M q := by
  intro U hU η
  obtain ⟨V, hV, hVU, hη⟩ := h U hU η
  obtain ⟨A, B, hA, hB, -, -, hAB⟩ :=
    exists_opens_inf_le h₁ h₂ ⊤ ⊤ V (subset_univ _) (subset_univ _) hV
  refine ⟨A, B, hA, hB, hAB.trans hVU, 0, 0, ?_⟩
  rw [← restrict_restrict hVU hAB, hη, restrict_zero, restrict_zero, restrict_zero, sub_zero]

/-- A class that vanishes near two sets vanishes near their union if classes of one degree less
split near the intersection. -/
theorem VanishesNear.union {K₁ K₂ : Set X} {ξ : Coh U M (q + 1)} (h₁ : VanishesNear K₁ ξ)
    (h₂ : VanishesNear K₂ ξ) (h : SplitsNear K₁ K₂ M q) : VanishesNear (K₁ ∪ K₂) ξ := by
  obtain ⟨V₁, hKV₁, hV₁, hξ₁⟩ := h₁
  obtain ⟨V₂, hKV₂, hV₂, hξ₂⟩ := h₂
  obtain ⟨η, hη⟩ := exists_obstruction q (restrict (sup_le hV₁ hV₂) ξ)
    (by rw [restrict_restrict, hξ₁]) (by rw [restrict_restrict, hξ₂])
  obtain ⟨A, B, hA, hB, hAB, η₁, η₂, hη'⟩ := h (V₁ ⊓ V₂) (fun x hx ↦ ⟨hKV₁ hx.1, hKV₂ hx.2⟩) η
  refine ⟨(A ⊓ V₁) ⊔ (B ⊓ V₂), union_subset (fun x hx ↦ Or.inl ⟨hA hx, hKV₁ hx⟩)
    (fun x hx ↦ Or.inr ⟨hB hx, hKV₂ hx⟩), (sup_le_sup inf_le_right inf_le_right).trans
    (sup_le hV₁ hV₂), ?_⟩
  rw [← restrict_restrict (sup_le hV₁ hV₂) (sup_le_sup inf_le_right inf_le_right)]
  refine hη _ _ inf_le_right inf_le_right (restrict inf_le_left η₁) (restrict inf_le_left η₂) ?_
  have h₃ := congrArg (restrict (inf_le_inf inf_le_left inf_le_left :
    (A ⊓ V₁) ⊓ (B ⊓ V₂) ≤ A ⊓ B)) hη'
  rw [restrict_restrict, restrict_sub, restrict_restrict, restrict_restrict] at h₃
  rw [restrict_restrict, restrict_restrict]
  exact h₃

/-- **Cutting into slabs.** Let `g` be a continuous real function on a compact set `K`. A class of
degree `q + 1` vanishes near `K` if it vanishes near every level set of `g` and if classes of degree
`q` split between the parts of `K` below and above every level. -/
theorem vanishesNear_of_level_sets {K : Set X} (hK : IsCompact K) {g : X → ℝ}
    (hg : ContinuousOn g K) (ξ : Coh U M (q + 1))
    (h₁ : ∀ t, VanishesNear (K ∩ g ⁻¹' {t}) ξ)
    (h₂ : ∀ s t, s ≤ t → SplitsNear (K ∩ g ⁻¹' Iic s) (K ∩ g ⁻¹' Icc s t) M q) :
    VanishesNear K ξ := by
  -- The class vanishes near the part of `K` over a neighbourhood of every value.
  have h₃ (t : ℝ) : ∃ δ > 0, VanishesNear (K ∩ g ⁻¹' Metric.ball t δ) ξ := by
    obtain ⟨V, hKV, hVU, hξ⟩ := h₁ t
    have hcomp : IsCompact (g '' (K \ V)) :=
      (hK.diff V.2).image_of_continuousOn (hg.mono sdiff_subset)
    have ht : t ∉ g '' (K \ V) := by
      rintro ⟨x, hx, rfl⟩
      exact hx.2 (hKV ⟨hx.1, rfl⟩)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.isOpen_iff.1 hcomp.isClosed.isOpen_compl t ht
    refine ⟨δ, hδ, V, fun x hx ↦ ?_, hVU, hξ⟩
    by_contra hxV
    exact hδ' hx.2 ⟨x, ⟨hx.1, hxV⟩, rfl⟩
  choose δ hδ hδ' using h₃
  obtain ⟨a, b, hab⟩ : ∃ a b, ∀ x ∈ K, g x ∈ Icc a b := by
    obtain ⟨a, ha⟩ := (hK.image_of_continuousOn hg).bddBelow
    obtain ⟨b, hb⟩ := (hK.image_of_continuousOn hg).bddAbove
    exact ⟨a, b, fun x hx ↦ ⟨ha ⟨x, hx, rfl⟩, hb ⟨x, hx, rfl⟩⟩⟩
  -- A uniform size for these neighbourhoods.
  obtain ⟨ε, hε, hε'⟩ := lebesgue_number_lemma_of_metric (s := Icc (a - 1) b)
    (c := fun t : ℝ ↦ Metric.ball t (δ t)) isCompact_Icc (fun _ ↦ Metric.isOpen_ball)
    fun t _ ↦ mem_iUnion.2 ⟨t, Metric.mem_ball_self (hδ t)⟩
  have h₄ (t : ℝ) (ht : t ∈ Icc (a - 1) b) : VanishesNear (K ∩ g ⁻¹' Icc t (t + ε / 2)) ξ := by
    obtain ⟨s, hs⟩ := hε' t ht
    refine (hδ' s).mono (inter_subset_inter_right _ (preimage_mono fun r hr ↦ hs ?_))
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
    linarith [hr.2]
  -- Add the slabs one after the other.
  have h₅ (n : ℕ) : VanishesNear (K ∩ g ⁻¹' Iic (a - 1 + n * (ε / 2))) ξ := by
    induction n with
    | zero =>
      refine (h₁ (a - 1)).mono ?_
      rintro x ⟨hxK, hx⟩
      have h₁ := (hab x hxK).1
      simp only [mem_preimage, mem_Iic, Nat.cast_zero, zero_mul, add_zero] at hx
      linarith
    | succ n ih =>
      set t := a - 1 + n * (ε / 2) with ht
      have hta : a - 1 ≤ t := by
        rw [ht]
        have : 0 ≤ (n : ℝ) * (ε / 2) := by positivity
        linarith
      by_cases htb : t ≤ b
      · have h₆ := (ih.union (h₄ t ⟨hta, htb⟩) (h₂ t (t + ε / 2) (by linarith)))
        refine h₆.mono ?_
        rintro x ⟨hxK, hx⟩
        simp only [mem_preimage, mem_Iic, Nat.cast_add, Nat.cast_one] at hx
        by_cases hxt : g x ≤ t
        · exact Or.inl ⟨hxK, hxt⟩
        · refine Or.inr ⟨hxK, (not_le.1 hxt).le, ?_⟩
          rw [ht]
          linarith
      · refine ih.mono fun x hx ↦ ⟨hx.1, ?_⟩
        exact (hab x hx.1).2.trans (not_le.1 htb).le
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - (a - 1)) / (ε / 2))
  rw [div_lt_iff₀ (by positivity)] at hn
  refine (h₅ n).mono fun x hx ↦ ⟨hx, ?_⟩
  have h₁ := (hab x hx).2
  simp only [mem_preimage, mem_Iic]
  linarith

/-- A sheaf of modules has no cohomology of positive degree near a point. -/
theorem acyclicNear_singleton (x : X) (M : SheafOfModules.{u} R) (q : ℕ) :
    AcyclicNear {x} M (q + 1) := by
  intro U hU ξ
  obtain ⟨V, hxV, hV, hξ⟩ := exists_restrict_eq_zero q ξ x (hU rfl)
  exact ⟨V, singleton_subset_iff.2 hxV, hV, hξ⟩

/-- The cohomology of the empty open set vanishes. -/
theorem coh_bot_eq_zero (q : ℕ) (M : SheafOfModules.{u} R) (ξ : Coh (⊥ : Opens X) M q) : ξ = 0 := by
  induction q generalizing M with
  | zero =>
    obtain ⟨s, rfl⟩ := exists_eq_ofSection ξ
    have h : s = 0 := TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf R).obj M)
      (fun i : PEmpty.{1} ↦ i.elim) ⊥ (fun i ↦ i.elim) bot_le _ _ fun i ↦ i.elim
    rw [h, ofSection_zero]
  | succ q ih =>
    obtain ⟨I, C, f, g, w, hS, hI⟩ := exists_flasque_embedding M
    obtain ⟨η, rfl⟩ := exists_connect_eq hS ξ (eq_zero_of_isFlasque hI _)
    rw [ih C η, connect_zero]

theorem acyclicNear_of_subsingleton {K : Set X} (hK : K.Subsingleton) (M : SheafOfModules.{u} R)
    (q : ℕ) : AcyclicNear K M (q + 1) := by
  rcases hK.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · exact fun U _ ξ ↦ ⟨⊥, empty_subset _, bot_le, coh_bot_eq_zero _ _ _⟩
  · exact acyclicNear_singleton x M q

/-- **Cohomological dimension near compact sets.** If `m` continuous real functions separate the
points of a compact set, cohomology with values in any sheaf of modules vanishes near the set in
degrees above `m`. -/
theorem acyclicNear_of_injective_coordinates [T2Space X] (m : ℕ) {K : Set X} (hK : IsCompact K)
    (c : Fin m → X → ℝ) (hc : ∀ i, ContinuousOn (c i) K)
    (hinj : ∀ x ∈ K, ∀ y ∈ K, (∀ i, c i x = c i y) → x = y) (M : SheafOfModules.{u} R) (q : ℕ)
    (hq : m ≤ q) : AcyclicNear K M (q + 1) := by
  induction m generalizing K q with
  | zero =>
    exact acyclicNear_of_subsingleton (fun x hx y hy ↦ hinj x hx y hy fun i ↦ i.elim0) M q
  | succ m ih =>
    obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by lia⟩
    let g := c (Fin.last m)
    have hg : ContinuousOn g K := hc _
    have hclosed {s : Set ℝ} (hs : IsClosed s) : IsCompact (K ∩ g ⁻¹' s) :=
      hK.of_isClosed_subset (hg.preimage_isClosed_of_isClosed hK.isClosed hs) inter_subset_left
    -- The level sets have one coordinate less.
    have hlevel (t : ℝ) (r : ℕ) (hr : m ≤ r) : AcyclicNear (K ∩ g ⁻¹' {t}) M (r + 1) := by
      refine ih (hclosed isClosed_singleton) (fun i ↦ c i.castSucc)
        (fun i ↦ (hc _).mono inter_subset_left) (fun x hx y hy h ↦ ?_) r hr
      refine hinj x hx.1 y hy.1 fun i ↦ ?_
      induction i using Fin.lastCases with
      | last => exact Eq.trans hx.2 (Eq.symm hy.2)
      | cast i => exact h i
    intro U hKU ξ
    refine vanishesNear_of_level_sets hK hg ξ
      (fun t ↦ hlevel t (q + 1) (by lia) U (inter_subset_left.trans hKU) ξ) fun s t hst ↦ ?_
    refine AcyclicNear.splitsNear (hclosed isClosed_Iic) (hclosed isClosed_Icc) ?_
    have h : (K ∩ g ⁻¹' Iic s) ∩ (K ∩ g ⁻¹' Icc s t) = K ∩ g ⁻¹' {s} := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨⟨hx, h₁⟩, -, h₂, -⟩
        exact ⟨hx, le_antisymm h₁ h₂⟩
      · rintro ⟨hx, rfl⟩
        exact ⟨⟨hx, le_rfl⟩, hx, le_rfl, hst⟩
    rw [h]
    exact hlevel s q (by lia)

end MathlibExt.Algebra.Category.ModuleCat.OpenCohomology
