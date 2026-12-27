/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.OperonStationaryDensity
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # Stationary densities of the noisy operon models: regulation functions and edge cases -/

namespace DomainsTest.Biology.SystemsBiology.OperonStationaryDensity

open Domains.Biology.SystemsBiology.OperonStationaryDensity Real MeasureTheory Set

-- For every real `K` and every `n ≠ 0`, the inducible regulation function at `0` equals `1 / K`:
-- `0 ^ n = 0`, and `1 / 0` is read as `0`.
example (K n : ℝ) (hn : n ≠ 0) : inducibleRegulation K n 0 = 1 / K := by
  rw [inducibleRegulation_apply, zero_rpow hn, add_zero, add_zero]

-- A zero denominator is read as `0`: for `K = -1` and every real `n`, the value at `1` is
-- `2 / 0 = 0`.
example (n : ℝ) : inducibleRegulation (-1) n 1 = 0 := by
  rw [inducibleRegulation_apply, one_rpow]
  norm_num

-- At a negative argument `x ^ n` is `|x| ^ n cos (n π)`, so `(-1) ^ (1 / 2) = 0` and, for `K = 2`
-- and `n = 1 / 2`, the value at `-1` is `1 / 2`.
example : inducibleRegulation 2 (1 / 2) (-1) = 1 / 2 := by
  rw [inducibleRegulation_apply, rpow_def_of_neg (by norm_num : (-1 : ℝ) < 0),
    show 1 / 2 * π = π / 2 by ring, cos_pi_div_two]
  norm_num

-- For `Λ, Δ > 0` and every real `n`, the regulation function `(1 + x ^ n) / (Λ + Δ x ^ n)` is
-- continuous on `(0, ∞)`, and its values at `x > 0` lie between `min (1 / Λ) (1 / Δ)` and
-- `max (1 / Λ) (1 / Δ)`; so it meets the hypotheses on `f` of the main theorem with
-- `m = min (1 / Λ) (1 / Δ)` and `M = max (1 / Λ) (1 / Δ)`.
example (Λ Δ n : ℝ) (hΛ : 0 < Λ) (hΔ : 0 < Δ) :
    ContinuousOn (fun x : ℝ => (1 + x ^ n) / (Λ + Δ * x ^ n)) (Ioi 0) ∧
      (∀ y ∈ Ioc (0 : ℝ) 1, min (1 / Λ) (1 / Δ) ≤ (1 + y ^ n) / (Λ + Δ * y ^ n)) ∧
      ∀ y > 0, |(1 + y ^ n) / (Λ + Δ * y ^ n)| ≤ max (1 / Λ) (1 / Δ) := by
  have key : ∀ y > 0, min (1 / Λ) (1 / Δ) ≤ (1 + y ^ n) / (Λ + Δ * y ^ n) ∧
      (1 + y ^ n) / (Λ + Δ * y ^ n) ≤ max (1 / Λ) (1 / Δ) := by
    intro y hy
    have ht : 0 < y ^ n := rpow_pos_of_pos hy n
    have hden : 0 < Λ + Δ * y ^ n := by positivity
    have e1 : (1 + y ^ n) / (Λ + Δ * y ^ n) - 1 / Λ =
        y ^ n * (Λ - Δ) / (Λ * (Λ + Δ * y ^ n)) := by
      field_simp
      ring
    have e2 : (1 + y ^ n) / (Λ + Δ * y ^ n) - 1 / Δ = (Δ - Λ) / (Δ * (Λ + Δ * y ^ n)) := by
      field_simp
      ring
    rcases le_total Δ Λ with h | h
    · have h1 : 0 ≤ y ^ n * (Λ - Δ) / (Λ * (Λ + Δ * y ^ n)) :=
        div_nonneg (mul_nonneg ht.le (by linarith)) (by positivity)
      have h2 : (Δ - Λ) / (Δ * (Λ + Δ * y ^ n)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      exact ⟨(min_le_left _ _).trans (by linarith), le_max_of_le_right (by linarith)⟩
    · have h1 : y ^ n * (Λ - Δ) / (Λ * (Λ + Δ * y ^ n)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith))
          (by positivity)
      have h2 : 0 ≤ (Δ - Λ) / (Δ * (Λ + Δ * y ^ n)) := div_nonneg (by linarith) (by positivity)
      exact ⟨(min_le_right _ _).trans (by linarith), le_max_of_le_left (by linarith)⟩
  refine ⟨fun x hx => ?_, fun y hy => (key y hy.1).1, fun y hy => ?_⟩
  · have hc : ContinuousAt (fun x : ℝ => x ^ n) x := continuousAt_rpow_const x n (Or.inl hx.ne')
    have hxn : 0 < x ^ n := rpow_pos_of_pos hx n
    exact ((continuousAt_const.add hc).div (continuousAt_const.add (continuousAt_const.mul hc))
      (add_pos hΛ (mul_pos hΔ hxn)).ne').continuousWithinAt
  · have hpos : 0 < (1 + y ^ n) / (Λ + Δ * y ^ n) := by
      have : 0 < y ^ n := rpow_pos_of_pos hy n
      positivity
    rw [abs_of_pos hpos]
    exact (key y hy).2

-- The inducible regulation function with `K = 10`, `n = 4` satisfies the hypotheses of the
-- bursting result with `m = 1/10` and `M = 1`, so for `κ_b = 5` and `b = 1` the bursting density
-- has integral `1` over `(0, ∞)` and solves the stationary bursting equation.
example : ∫ x in Ioi 0, stationaryDensity (inducibleRegulation 10 4) 5 1 x = 1 ∧
    IsBurstStationary (inducibleRegulation 10 4) 5 1
      (stationaryDensity (inducibleRegulation 10 4) 5 1) := by
  have hf : inducibleRegulation 10 4 = fun x => (1 + x ^ (4 : ℝ)) / (10 + x ^ (4 : ℝ)) :=
    funext fun x => inducibleRegulation_apply 10 4 x
  have hcont : ContinuousOn (inducibleRegulation 10 4) (Ioi 0) := by
    rw [hf]
    refine ((continuous_const.add (continuous_rpow_const (by norm_num))).div
      (continuous_const.add (continuous_rpow_const (by norm_num))) fun x => ?_).continuousOn
    have : 0 ≤ x ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]; positivity
    exact (by linarith : (0 : ℝ) < 10 + x ^ (4 : ℝ)).ne'
  have hm : ∀ y ∈ Ioc (0 : ℝ) 1, 1 / 10 ≤ inducibleRegulation 10 4 y := by
    intro y hy
    have : 0 < y ^ (4 : ℝ) := rpow_pos_of_pos hy.1 _
    rw [hf, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hM : ∀ y > 0, |inducibleRegulation 10 4 y| ≤ 1 := by
    intro y hy
    have : 0 < y ^ (4 : ℝ) := rpow_pos_of_pos hy _
    rw [hf, abs_of_pos (by positivity), div_le_one (by positivity)]
    linarith
  obtain ⟨-, -, h1, h2, -⟩ := stationaryDensity_operon.1 (inducibleRegulation 10 4) (1 / 10) 1 5 1
    hcont (by norm_num) hm hM (by norm_num) (by norm_num)
  exact ⟨h1, h2⟩

-- For `b = 0` the bursting kernel is read as `0`, and the stationary bursting equation loses its
-- integral term.
example (f u : ℝ → ℝ) (κ : ℝ) :
    IsBurstStationary f κ 0 u ↔ ∀ x > 0, HasDerivAt (fun y => y * u y) (κ * f x * u x) x := by
  simp [isBurstStationary_iff]

-- For `κ = 0` and `b = 0` the profile is `x⁻¹` on `(0, ∞)`, which is not integrable there, so the
-- stationary-density formula is identically `0`.
example (f : ℝ → ℝ) (x : ℝ) : stationaryDensity f 0 0 x = 0 := by
  rcases le_or_gt x 0 with hx | hx
  · exact stationaryDensity_of_nonpos hx
  rw [stationaryDensity_of_pos hx]
  have hni : ¬ IntegrableOn (fun y => if 0 < y then y⁻¹ * rexp (-y / 0) *
      rexp (0 * ∫ z in (1 : ℝ)..y, f z / z) else 0) (Ioi 0) := fun hint => by
    have hrpow : IntegrableOn (fun y : ℝ => y ^ (-1 : ℝ)) (Ioo 0 1) :=
      (hint.mono_set Ioo_subset_Ioi_self).congr_fun (fun y hy => by simp [hy.1, rpow_neg_one])
        measurableSet_Ioo
    exact absurd ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mp hrpow) (lt_irrefl _)
  rw [integral_undef hni, div_zero]

-- The zero function solves the stationary bursting equation for every regulation function, so
-- the uniqueness clause needs its normalization to integral `1`.
example (f : ℝ → ℝ) (κ b : ℝ) : IsBurstStationary f κ b fun _ => 0 := by
  rw [isBurstStationary_iff]
  intro x _
  simpa using (hasDerivAt_const x (0 : ℝ))

-- The zero function is stationary with a reflecting boundary at `0` for every regulation function
-- and all parameters, so the uniqueness clause for degradation noise needs its normalization too.
example (f : ℝ → ℝ) (γ κd σ : ℝ) : IsReflectingStationary f γ κd σ fun _ => 0 := by
  have hJ : degradationCurrent f γ κd σ (fun _ => 0) = fun _ => 0 :=
    funext fun x => by simp [degradationCurrent_apply]
  rw [isReflectingStationary_iff, hJ]
  exact ⟨fun x _ => by simp, fun x _ => hasDerivAt_const x 0, tendsto_const_nhds⟩

end DomainsTest.Biology.SystemsBiology.OperonStationaryDensity
