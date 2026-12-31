/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.RosenbaumBoundingSums
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Checks for Rosenbaum's bounding sums -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BoundedContinuousFunction NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : ℕ → ℕ → Ω → Bool)
    (hind : ∀ n, iIndepFun ((range n).restrict (B n)) μ)
    (hmeas : ∀ n, ∀ i ∈ range n, Measurable (B n i))

-- Equal scores within each row give a maximum share of 1/n at any positive scale.
-- In particular, a n = 1/n gives a raw variance tending to zero.
include hind hmeas in
example (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (hlaw : ∀ n, ∀ i ∈ range n,
      μ.map (B n i) = bernoulliMeasure true false ⟨p, hp.1.le, hp.2.le⟩)
    (a : ℕ → ℝ≥0) (ha : ∀ n, 0 < n → 0 < a n) :
    ∀ f : ℝ →ᵇ ℝ,
      Tendsto (fun n => ∫ x, f x ∂(μ.map (fun ω =>
        ((∑ i ∈ range n, (a n : ℝ) * (if B n i ω then 1 else 0)) -
          p * ((n : ℝ) * (a n : ℝ))) /
        Real.sqrt (p * (1 - p) * ((n : ℝ) * (a n : ℝ) ^ 2)))))
        atTop (𝓝 (∫ x, f x ∂(gaussianReal 0 1))) := by
  have hpos (n : ℕ) (hn : 0 < n) : 0 < ∑ _i ∈ range n, (a n : ℝ) ^ 2 := by
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr hn) (pow_pos (NNReal.coe_pos.mpr (ha n hn)) 2)
  have hmax : Tendsto (fun n => ((range n).sup fun _ => a n ^ 2).toReal /
      (∑ _i ∈ range n, (a n : ℝ) ^ 2)) atTop (𝓝 0) := by
    refine (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [sup_const (nonempty_range_iff.mpr hn.ne'), NNReal.coe_pow, sum_const, card_range,
      nsmul_eq_mul, div_mul_cancel_right₀ (pow_pos (NNReal.coe_pos.mpr (ha n hn)) 2).ne',
      one_div]
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    rosenbaum_bounding_sums_clt p hp (fun n _ => a n) B hind hmeas hlaw hpos hmax

-- The lower bound has centering coefficient 1/(1 + Γ) and variance factor Γ/(1 + Γ)².
include hind hmeas in
example (Γ : ℝ) (hΓ : 1 ≤ Γ) (r : Set.Icc (0 : ℝ) 1) (hr : (r : ℝ) = 1 / (1 + Γ))
    (hlaw : ∀ n, ∀ i ∈ range n, μ.map (B n i) = bernoulliMeasure true false r)
    (q : ℕ → ℕ → ℝ≥0)
    (hpos : ∀ n, 0 < n → 0 < ∑ i ∈ range n, (q n i : ℝ) ^ 2)
    (hmax : Tendsto (fun n => ((range n).sup fun i => q n i ^ 2).toReal /
      (∑ i ∈ range n, (q n i : ℝ) ^ 2)) atTop (𝓝 0)) :
    ∀ f : ℝ →ᵇ ℝ,
      Tendsto (fun n => ∫ x, f x ∂(μ.map (fun ω =>
        ((∑ i ∈ range n, (q n i : ℝ) * (if B n i ω then 1 else 0)) -
          1 / (1 + Γ) * ∑ i ∈ range n, (q n i : ℝ)) /
        Real.sqrt (Γ / (1 + Γ) ^ 2 * ∑ i ∈ range n, (q n i : ℝ) ^ 2))))
        atTop (𝓝 (∫ x, f x ∂(gaussianReal 0 1))) := by
  have hΓ' : 0 < Γ := lt_of_lt_of_le one_pos hΓ
  have hd : 0 < 1 + Γ := add_pos one_pos hΓ'
  have hp : (r : ℝ) ∈ Set.Ioo 0 1 := by
    rw [hr]
    exact ⟨div_pos one_pos hd, (div_lt_one hd).mpr (lt_add_of_pos_right _ hΓ')⟩
  have hv : 1 / (1 + Γ) * (1 - 1 / (1 + Γ)) = Γ / (1 + Γ) ^ 2 := by
    rw [one_sub_div hd.ne', add_sub_cancel_left, div_mul_div_comm, one_mul, sq]
  simpa only [hr, hv] using rosenbaum_bounding_sums_clt r hp q B hind hmeas hlaw hpos hmax
