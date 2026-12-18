/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.SupercriticalSequence

open Filter FormalMultilinearSeries PowerSeries
open scoped ENNReal Topology

private noncomputable def linearSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  ofScalars ℝ (fun n => coeff n (X : PowerSeries ℝ))

private lemma linearSeries_radius : linearSeries.radius = ∞ := by
  apply radius_eq_top_of_forall_image_add_eq_zero _ 2
  intro n
  have h : n + 2 ≠ 1 := by omega
  simp [linearSeries, coeff_X, h]

private lemma linearSeries_sum (x : ℝ) : linearSeries.sum x = x := by
  change ofScalarsSum (fun n => coeff n (X : PowerSeries ℝ)) x = x
  rw [ofScalars_sum_eq, tsum_eq_single 1]
  · simp [coeff_X]
  · intro n hn
    simp [coeff_X, hn]

-- The geometric sequence construction with inner series X has infinite radial limit.
example : IsSupercriticalSequence ((1 - X : PowerSeries ℝ)⁻¹) (X : PowerSeries ℝ) := by
  change (∀ n, 0 ≤ coeff n (X : PowerSeries ℝ)) ∧ constantCoeff (X : PowerSeries ℝ) = 0 ∧
    0 < linearSeries.radius ∧ (1 - X : PowerSeries ℝ) * (1 - X)⁻¹ = 1 ∧ _
  refine ⟨?_, by simp, by simp [linearSeries_radius], ?_, ∞, by simp, ?_⟩
  · intro n
    by_cases h : n = 1 <;> simp [coeff_X, h]
  · exact PowerSeries.mul_inv_cancel _ (by simp)
  · change Tendsto (fun x : ℝ≥0∞ => ENNReal.ofReal (linearSeries.sum x.toReal))
      (𝓝[Set.Iio linearSeries.radius] linearSeries.radius) (𝓝 ∞)
    rw [linearSeries_radius]
    apply (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (show ENNReal.ofReal (linearSeries.sum x.toReal) = x by
      rw [linearSeries_sum, ENNReal.ofReal_toReal hx.ne]).symm

-- The same inner series cannot make the wrong formal reciprocal supercritical.
example : ¬ IsSupercriticalSequence (0 : PowerSeries ℝ) (X : PowerSeries ℝ) := by
  intro h
  have hm : (1 - X : PowerSeries ℝ) * 0 = 1 := h.2.2.2.1
  simp at hm

-- With G=0 the reciprocal relation holds, but the radial limit is zero.
example : ¬ IsSupercriticalSequence (1 : PowerSeries ℝ) (0 : PowerSeries ℝ) := by
  intro h
  obtain ⟨L, hL, hlim⟩ := h.2.2.2.2
  have he : ofScalars ℝ (fun n => coeff n (0 : PowerSeries ℝ)) = 0 := by
    rw [show (fun n => coeff n (0 : PowerSeries ℝ)) = (0 : ℕ → ℝ) by
      funext n
      simp]
    exact ofScalars_series_eq_zero_of_scalar_zero ℝ ℝ
  rw [he] at hlim
  have hz : Tendsto (fun _ : ℝ≥0∞ => (0 : ℝ≥0∞)) (𝓝[Set.Iio ∞] ∞) (𝓝 L) := by
    simpa [FormalMultilinearSeries.sum] using hlim
  let : (𝓝[Set.Iio (∞ : ℝ≥0∞)] ∞).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, by simp⟩
  have hzero : (0 : ℝ≥0∞) = L := tendsto_nhds_unique tendsto_const_nhds hz
  rw [← hzero] at hL
  simp at hL
