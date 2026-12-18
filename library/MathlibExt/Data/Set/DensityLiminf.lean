/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Set.Density

/-!
# Lower density on inclusive intervals

The lower density of a set of natural numbers can be computed by counting on
`[1, N]` and dividing by `N`.
-/

open Filter
open scoped Topology

private theorem liminf_le_of_endpoint_bound (u v : ℕ → ℝ)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n) (hv1 : ∀ n, v n ≤ 1)
    (hclose : ∀ n, |u n - v n| ≤ 1 / (n : ℝ)) :
    liminf u atTop ≤ liminf v atTop := by
  apply liminf_le_of_le (isBoundedUnder_of ⟨0, hu⟩)
  intro b hb
  apply (le_liminf_iff (isBoundedUnder_of ⟨1, hv1⟩).isCoboundedUnder_ge
    (isBoundedUnder_of ⟨0, hv⟩)).2
  intro a hab
  have he := tendsto_one_div_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (sub_pos.mpr hab))
  filter_upwards [hb, he] with n hbn hen
  have hdiff := (abs_le.mp (hclose n)).2
  linarith

namespace Set

open scoped Classical in
/-- The natural lower density of a set of natural numbers can be computed from the proportion
of its elements in the inclusive interval `[1, N]` as `N` tends to infinity. -/
public theorem lowerDensity_eq_liminf_Icc (S : Set ℕ) :
    S.lowerDensity = liminf (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => n ∈ S)).card : ℝ) / (N : ℝ)) atTop := by
  let u : ℕ → ℝ := fun N =>
    (((Finset.Icc 1 N).filter (fun n => n ∈ S)).card : ℝ) / (N : ℝ)
  let v : ℕ → ℝ := fun N => S.partialDensity Set.univ N
  have hv_eq (N : ℕ) : v N =
      (((Finset.range N).filter (fun n => n ∈ S)).card : ℝ) / (N : ℝ) := by
    dsimp [v, Set.partialDensity]
    simp only [Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
    congr 2
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp only [Set.mem_inter_iff, Set.mem_Iio, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_range]
    tauto
  have hu0 (N : ℕ) : 0 ≤ u N := by dsimp [u]; positivity
  have hv0 (N : ℕ) : 0 ≤ v N := by rw [hv_eq]; positivity
  have hu1 (N : ℕ) : u N ≤ 1 := by
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg N)
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp :
      (Finset.Icc 1 N).card = N)
  have hv1 (N : ℕ) : v N ≤ 1 := Set.partialDensity_le_one _ _ _
  have hclose (N : ℕ) : |u N - v N| ≤ 1 / (N : ℝ) := by
    rw [hv_eq]
    dsimp [u]
    rw [← sub_div, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ N from Nat.cast_nonneg N)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    let s := (Finset.Icc 1 N).filter (fun n => n ∈ S)
    let t := (Finset.range N).filter (fun n => n ∈ S)
    have hst : s ⊆ insert N t := by
      intro n hn
      simp only [s, Finset.mem_filter, Finset.mem_Icc] at hn
      by_cases h : n = N
      · simp [h]
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hn.2⟩)
    have hts : t ⊆ insert 0 s := by
      intro n hn
      simp only [t, Finset.mem_filter, Finset.mem_range] at hn
      by_cases h : n = 0
      · simp [h]
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hn.2⟩)
    have hs : s.card ≤ t.card + 1 :=
      (Finset.card_le_card hst).trans (Finset.card_insert_le _ _)
    have ht : t.card ≤ s.card + 1 :=
      (Finset.card_le_card hts).trans (Finset.card_insert_le _ _)
    have hs' : (s.card : ℝ) ≤ t.card + 1 := by exact_mod_cast hs
    have ht' : (t.card : ℝ) ≤ s.card + 1 := by exact_mod_cast ht
    change |(s.card : ℝ) - t.card| ≤ 1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact le_antisymm
    (liminf_le_of_endpoint_bound v u hv0 hu0 hu1 (fun n => by
      simpa only [abs_sub_comm] using hclose n))
    (liminf_le_of_endpoint_bound u v hu0 hv0 hv1 hclose)

end Set
