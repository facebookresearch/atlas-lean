/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.BigBangAncestralReconstruction

open Phylogenetics.AncestralState Set

example : (∑ i : Fin 2, Real.cos (Real.pi * (fun _ : Fin 2 ↦ (0 : ℝ)) i) / (1 / 2)) /
    (2 : ℝ) ∉ Icc (-1 : ℝ) 1 := by
  have h := one_lt_boundedBrownian_correctedMean (k := 1) (fun _ ↦ 0)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩)
  exact fun hm ↦ h.not_ge hm.2

-- Nonclosed transformed state range: no closest point in `(0, 1)` exists at zero.
example (δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℝ → Ioo (0 : ℝ) 1, Measurable d ∧
      ∀ x (ρ : Ioo (0 : ℝ) 1), dist (d x : ℝ) ρ ≤ 2 * dist x ρ + 3 * δ := by
  let : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num⟩⟩
  exact exists_measurable_score_decoder Subtype.val hδ

-- The ordinary Brownian transition family satisfies the moment assumptions at all heights.
open MeasureTheory ProbabilityTheory in
private noncomputable def brownianTrait (H : ℝ) : AffineTrait ℝ H where
  K t := ⟨fun ρ ↦ gaussianReal ρ t.toNNReal,
    measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)⟩
  markov _ := ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))⟩
  φ := id
  embedding := .id
  u _ := 1
  v _ := 0
  C _ := 1
  C_nonneg _ := zero_le_one
  continuous_u := continuousOn_const
  continuous_v := continuousOn_const
  u_pos _ _ := zero_lt_one
  square_integrable t _ ρ := memLp_id_gaussianReal' 2 (by norm_num)
  mean t _ ρ := by
    change (∫ y, y ∂gaussianReal ρ t.toNNReal) = 1 * ρ + 0
    simp
  var_bound t ht ρ := by
    change variance id (gaussianReal ρ t.toNNReal) ≤ 1 * t
    simp [Real.coe_toNNReal _ ht.1]

-- Equal-length branches issuing either from the root or from a common positive stem.
private noncomputable def stemStar (b : ℝ) (hb : 0 ≤ b) (hb₁ : b < 1) : LineageTree (ℝ × ℕ) where
  H := 1
  height _ := 1
  split i j := if i = j then 1 else b
  path i s := (min s 1, if min s 1 ≤ b then 0 else i + 1)
  depth := Prod.fst
  height_pos _ := zero_lt_one
  height_le _ := le_rfl
  split_nonneg _ _ := by split <;> first | exact hb | norm_num
  split_self _ := by simp
  split_comm i j := by simp [eq_comm]
  split_lt h := by simpa [h] using hb₁
  depth_path _ _ _ := rfl
  stopped _ _ h := by simp [min_eq_right h]
  same_path hij s _ := by
    by_cases hs : s ≤ b
    · simp [min_le_of_left_le hs, hs, hij]
    · have hmin : ¬min s 1 ≤ b := not_le.mpr (lt_min (lt_of_not_ge hs) hb₁)
      simp [hmin, hs, hij]

example : (stemStar 0 le_rfl zero_lt_one).BigBang := by
  classical
  apply (LineageTree.bigBang_iff_infinite_cut _).mpr
  intro s hs
  have hi : Function.Injective (fun i ↦ (stemStar 0 le_rfl zero_lt_one).path i s) := by
    intro i j h
    have hmin : ¬min s 1 ≤ 0 := not_le.mpr (lt_min hs zero_lt_one)
    have he := congrArg Prod.snd h
    change (if min s 1 ≤ 0 then 0 else i + 1) = (if min s 1 ≤ 0 then 0 else j + 1) at he
    simpa only [ite_eq_right hmin, Nat.add_right_cancel_iff] using he
  exact Set.infinite_range_of_injective hi

private theorem halfStem_not_bigBang : ¬(stemStar (1 / 2) (by norm_num) (by norm_num)).BigBang := by
  intro h
  have hi := (LineageTree.bigBang_iff_infinite_cut _).mp h (1 / 2) (by norm_num)
  apply hi
  apply (Set.finite_singleton ((1 / 2 : ℝ), (0 : ℕ))).subset
  rintro _ ⟨i, rfl⟩
  norm_num [stemStar]

-- The same pair of roots and the same strict upper bound work at every sample size.
open MeasureTheory in
example {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] (P : S → Measure Ω)
    [∀ ρ, IsProbabilityMeasure (P ρ)] (Y : (ℝ × ℕ) → Ω → S) (hY : ∀ v, Measurable (Y v))
    (hc : (stemStar (1 / 2) (by norm_num) (by norm_num)).OverlappingScreenedCuts P Y) :
    let T := stemStar (1 / 2) (by norm_num) (by norm_num)
    let L := fun n ρ ↦ (P ρ).map (fun ω (i : Fin n) ↦ Y (T.path i (T.height i)) ω)
    ∃ (a b : S) (c : ℝ), a ≠ b ∧ c < 1 ∧ ∀ n, tvDist (L n a) (L n b) / 2 ≤ c := by
  let T := stemStar (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, a, b, c, hab, hc₁, hcut, hall, _⟩ :=
    T.exists_uniform_leaf_tv_bound_of_not_bigBang P Y hY hc halfStem_not_bigBang
  exact ⟨a, b, c, hab, hc₁, fun n ↦ (hall n).trans hcut⟩

/-! # Truncation and restriction tests for the unit-edge fork -/

@[expose] public section

open Phylogenetics.AncestralReconstruction

-- The first tree has one leaf; after three additions there are four tips but only two
-- distinguishable at depth one. Truncating at depth two instead retains every tip.
example : forkTips 0 = {[0]} := by decide
example : (forkTips 3).card = 4 := by decide
example : (forkTips 3).image (List.take 1) = {[0], [1]} := by decide
example : (forkTips 3).image (List.take 2) = forkTips 3 := by decide

-- Each of the original configurations is retained when a new leaf is added.
example (n : ℕ) : forkTips n ⊆ forkTips (n + 1) := forkTips_geometry.1 (Nat.le_succ n)

open ProbabilityTheory.RootReconstruction
open Domains.Biology.Phylogenetics.BigBang (IsRegularDiscrete)

-- With two candidate states and communication between every pair, disjointness fails.
example {Q : Matrix (Fin 2) (Fin 2) ℝ} (h : IsRegularDiscrete Q) :
    ¬ (Set.univ : Set (Fin 2)).PairwiseDisjoint (reachableStates Q) := by
  intro hd
  have hs := (pairwiseDisjoint_reachableStates_iff h.2.2 _).mp hd
  exact (by decide : (0 : Fin 2) ≠ 1) (hs (Set.mem_univ 0) (Set.mem_univ 1))
