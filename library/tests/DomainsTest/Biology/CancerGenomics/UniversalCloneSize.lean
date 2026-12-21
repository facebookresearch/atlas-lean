/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.UniversalCloneSize

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Tests for clone sizes under general wild-type growth: the variable `ξ` and the
birth–death generating function at concrete points, including the junk value at `s = 1`;
exponential wild-type growth (the Lea–Coulson case; constant size for rate `0`) as a general
growth function with growth exponent `δ`, and a decreasing and a zero function that are not;
`a_t = t` for constant size; immortal mutants (`β = 0`) never go extinct; the clone law sums to
`1`, so it is not identically zero; `E[s^{Y_t}] = β` at `s = β`; the subexponential limits
`log 2`, `1` and `1 / 2`, a cross-check of the series form against Mathlib's logarithm series,
and the Lea–Coulson instances of Lemma 1 and Corollary 1. -/

@[expose] public section

open Real Filter Topology Set MeasureTheory
open MathlibExt.Probability.LinearBirthDeath Domains.Biology.CancerGenomics.UniversalCloneSize

namespace DomainsTest.Biology.CancerGenomics.UniversalCloneSize

/-! ### The birth–death generating function -/

example : xi 0 (1 / 2) = -1 := by norm_num [xi]

example : xi 0 (1 / 2) ≠ 1 := by norm_num [xi]

-- Lean's convention `x / 0 = 0` at `s = 1`.
example : xi (1 / 2) 1 = 0 := by norm_num [xi]

-- At time `0` the process is one cell, so `𝒵_0(s) = s`.
example : bdGF (1 / 2) 0 (1 / 4) = 1 / 4 := by norm_num [bdGF, xi]

example : bdGF 0 0 (1 / 2) ≠ 0 := by norm_num [bdGF, xi]

/-- At `s = β`, `ξ = 0` and `𝒵_t(β) = β`. -/
theorem bdGF_self (β t : ℝ) : bdGF β t β = β := by simp [bdGF, xi]

/-! ### Growth functions -/

/-- Exponential wild-type growth `n τ = e^{δ τ}` for `τ ≥ 0` and `0` for `τ < 0`. -/
noncomputable def expGrowth (δ τ : ℝ) : ℝ := if τ < 0 then 0 else exp (δ * τ)

theorem isGrowthFunction_expGrowth {δ : ℝ} (hδ : 0 ≤ δ) : IsGrowthFunction (expGrowth δ) where
  eq_zero_of_neg := by
    intro τ h
    simp [expGrowth, h]
  pos := by
    intro τ h
    simp only [expGrowth, not_lt.2 h.le, ↓reduceIte]
    exact exp_pos _
  continuousOn := by
    have h : ContinuousOn (fun τ : ℝ => exp (δ * τ)) (Ioi 0) := by fun_prop
    refine h.congr fun τ hτ => ?_
    simp [expGrowth, not_lt.2 (le_of_lt (mem_Ioi.1 hτ))]
  monotoneOn := by
    intro a ha b hb hab
    simp only [expGrowth, not_lt.2 (le_of_lt (mem_Ioi.1 ha)), not_lt.2 (le_of_lt (mem_Ioi.1 hb)),
      ↓reduceIte]
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left hab hδ)
  exists_tendsto_ratio := by
    intro x hx
    refine ⟨exp (-δ * x), exp_pos _, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop x] with t ht
    simp only [expGrowth, not_lt.2 (by linarith : 0 ≤ t - x), not_lt.2 (by linarith : 0 ≤ t),
      ↓reduceIte]
    rw [← exp_sub]
    congr 1
    ring

theorem tendsto_log_expGrowth (δ : ℝ) :
    Tendsto (fun t => log (expGrowth δ t) / t) atTop (𝓝 δ) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have := ht.ne'
  simp only [expGrowth, not_lt.2 ht.le, ↓reduceIte, log_exp]
  field_simp

-- A decreasing function is not a growth function.
example : ¬ IsGrowthFunction (fun τ : ℝ => if τ < 0 then 0 else exp (-τ)) := by
  intro h
  have := h.monotoneOn (mem_Ioi.2 one_pos) (mem_Ioi.2 two_pos) one_le_two
  norm_num at this

-- The zero function is not positive.
example : ¬ IsGrowthFunction (fun _ : ℝ => (0 : ℝ)) := fun h => lt_irrefl _ (h.pos 1 one_pos)

-- Lemma 1 for exponential growth.
example : Tendsto (fun t => expGrowth 2 (t - 3) / expGrowth 2 t) atTop (𝓝 (exp (-2 * 3))) :=
  (isGrowthFunction_expGrowth (by norm_num)).tendsto_ratio (tendsto_log_expGrowth 2) (by norm_num)

example : ∃ δ, 0 ≤ δ ∧ Tendsto (fun t => log (expGrowth 2 t) / t) atTop (𝓝 δ) :=
  (isGrowthFunction_expGrowth (by norm_num)).exists_tendsto_log_div

/-! ### The clone size law -/

theorem cloneMass_expGrowth_zero {t : ℝ} (ht : 0 ≤ t) : cloneMass (expGrowth 0) t = t := by
  unfold cloneMass
  rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) ?_]
  · simp
  intro τ hτ
  rw [uIcc_of_le ht] at hτ
  simp [expGrowth, not_lt.2 hτ.1]

example : cloneMass (expGrowth 0) 1 ≠ 0 := by
  rw [cloneMass_expGrowth_zero zero_le_one]
  norm_num

-- Immortal mutants never go extinct.
example (t : ℝ) : clonePmf (expGrowth 0) 0 t 0 = 0 := by
  simp [clonePmf, prob, extinctionProb]

example : HasSum (fun k => clonePmf (expGrowth 1) (1 / 2) 2 k) 1 :=
  hasSum_clonePmf (isGrowthFunction_expGrowth zero_le_one) (by norm_num) (by norm_num)

example : ¬ ∀ k, clonePmf (expGrowth 0) 0 1 k = 0 := by
  intro h
  have h1 := hasSum_clonePmf (isGrowthFunction_expGrowth le_rfl) le_rfl one_pos
  simp only [h] at h1
  exact one_ne_zero (h1.unique hasSum_zero)

example : cloneGF (expGrowth 0) (1 / 2) 1 (1 / 2) = 1 / 2 := by
  unfold cloneGF
  simp only [bdGF_self, intervalIntegral.integral_mul_const]
  change (cloneMass (expGrowth 0) 1)⁻¹ * (cloneMass (expGrowth 0) 1 * (1 / 2)) = 1 / 2
  rw [cloneMass_expGrowth_zero zero_le_one]
  norm_num

-- Immortal mutants: `E[0^{Y_t}] = P(Y_t = 0) = 0`.
example : cloneGF (expGrowth 0) 0 1 0 = 0 := by simp [cloneGF, bdGF, xi]

example : cloneGF (expGrowth 0) 0 1 0 ≠ 1 := by simp [cloneGF, bdGF, xi]

example : HasSum (fun k => clonePmf (expGrowth 1) (1 / 2) 2 k * (1 / 3) ^ k)
    (cloneGF (expGrowth 1) (1 / 2) 2 (1 / 3)) :=
  hasSum_clonePmf_mul_pow (isGrowthFunction_expGrowth zero_le_one) (by norm_num) (by norm_num)
    (by norm_num) (by rw [abs_lt]; norm_num)

/-! ### The large-time limits -/

example : limitGF 0 0 (1 / 2) = log 2 := by
  rw [limitGF_zero (by norm_num) (by norm_num)]
  norm_num [xi]

example : limitGF 0 0 (1 / 2) ≠ 0 := by
  rw [limitGF_zero (by norm_num) (by norm_num)]
  norm_num [xi]

example (β δ : ℝ) : limitGF β δ β = 0 := by simp [limitGF, bdGF_self]

-- The series form agrees with Mathlib's series for `-log (1 - x)`.
example : limitGF 0 0 (1 / 3) = log (3 / 2) := by
  have hξ : |xi 0 (1 / 3)| < 1 := by rw [abs_lt]; norm_num [xi]
  have h1 := hasSum_limitGF (β := 0) (δ := 0) (s := 1 / 3) (by norm_num) le_rfl
    (by rw [abs_lt]; norm_num) hξ
  have h2 := hasSum_pow_div_log_of_abs_lt_one hξ
  have h3 : (fun k : ℕ => xi 0 (1 / 3) ^ (k + 1) / (0 / (1 - 0) + ((k : ℝ) + 1))) =
      fun k : ℕ => xi 0 (1 / 3) ^ (k + 1) / ((k : ℝ) + 1) := by
    funext k
    simp
  rw [h3] at h1
  have := h1.unique h2
  norm_num [xi] at this
  linarith

example : limitMass (1 / 2) 0 1 = 1 := by
  rw [limitMass_zero (by norm_num) (by norm_num) le_rfl]
  norm_num

example : limitMass (1 / 2) 0 2 = 1 / 2 := by
  rw [limitMass_zero (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : limitMass (1 / 2) 0 2 ≠ 1 := by
  rw [limitMass_zero (by norm_num) (by norm_num) (by norm_num)]
  norm_num

-- Corollary 1 for exponential growth (Lea–Coulson) with immortal mutants.
example {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun t => clonePmf (expGrowth 1) 0 t k) atTop (𝓝 (1 * limitMass 0 1 k)) :=
  tendsto_clonePmf_of_pos (isGrowthFunction_expGrowth zero_le_one) (tendsto_log_expGrowth 1)
    one_pos le_rfl one_pos hk

example : Tendsto (fun t => cloneMass (expGrowth 1) t / expGrowth 1 t) atTop (𝓝 1⁻¹) :=
  tendsto_cloneMass_div (isGrowthFunction_expGrowth zero_le_one) (tendsto_log_expGrowth 1)
    one_pos

end DomainsTest.Biology.CancerGenomics.UniversalCloneSize
