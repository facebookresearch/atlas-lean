/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ThresholdSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.NormNum

/-! # Infinite-radius crossing with no linear term -/

open Filter FormalMultilinearSeries ThresholdSeries
open PowerSeries (X coeff coeff_X_pow IsSupercriticalSequence)
open scoped ENNReal Topology

private noncomputable def square : PowerSeries ℝ := X ^ 2

private lemma square_radius : (R square).radius = ∞ := by
  apply radius_eq_top_of_forall_image_add_eq_zero _ 3
  intro n
  have h : n + 3 ≠ 2 := by omega
  simp [R, square, coeff_X_pow, h]

private lemma square_sum (x : ℝ) : (R square).sum x = x ^ 2 := by
  change ofScalarsSum (fun n => coeff n square) x = x ^ 2
  rw [ofScalars_sum_eq, tsum_eq_single 2]
  · simp [square]
  · intro n hn
    simp [square, coeff_X_pow, hn]

private lemma square_supercritical : IsSupercriticalSequence (1 - square)⁻¹ square := by
  refine ⟨?_, by simp [square], show 0 < (R square).radius by simp [square_radius],
    PowerSeries.mul_inv_cancel _ (by simp [square]), ∞, by simp, ?_⟩
  · intro n
    rw [square, coeff_X_pow]
    split <;> norm_num
  · change Tendsto (fun x : ℝ≥0∞ => ENNReal.ofReal ((R square).sum x.toReal))
      (𝓝[<] (R square).radius) (𝓝 ∞)
    rw [square_radius]
    have h : Tendsto (fun x : ℝ≥0∞ => x ^ 2) (𝓝[<] ∞) (𝓝 ∞) := by
      simpa using ((ENNReal.continuous_pow 2).tendsto ∞).mono_left nhdsWithin_le_nhds
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [square_sum, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]

/-- The positive crossing of `X²` is one, and its complex derivative there is two. -/
example : (∀ x : ℝ, 0 ≤ x → x < 1 → (R square).sum x < 1) ∧
    HasDerivAt (C square).sum (2 : ℂ) 1 := by
  obtain ⟨_, σ, _, _, _, unique, below, d, _, dr, dc⟩ := crossing _ _ square_supercritical
  have hσ := unique 1 zero_lt_one (by rw [square_radius]; exact ENNReal.ofReal_lt_top)
    (by rw [square_sum, one_pow])
  subst σ
  have h : HasDerivAt (R square).sum 2 1 := by
    rw [show (R square).sum = fun x => x ^ 2 from funext square_sum]
    simpa using hasDerivAt_pow 2 (1 : ℝ)
  exact ⟨below, by simpa [dr.unique h] using dc⟩
