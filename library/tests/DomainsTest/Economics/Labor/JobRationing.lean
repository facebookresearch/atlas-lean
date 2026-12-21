/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Labor.JobRationing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-!
# Tests for job rationing with rigid wages

* The job-finding probability `f(θ) = θ/(1 + θ)`, with `s = δ = 1/2`, is a matching environment:
  `q(θ) = 1/(1 + θ)`. Its Beveridge curve at `θ = 1` is `2/3`.
* In the rationing model with `α = 1/2`, `w₀ = 1` and `γ = 0`, at `a = 1` and recruiting cost
  `c = 40/31`, tightness `1/30` and employment `1/16` form an equilibrium, so the conditions can
  be met. The threshold is `a^R = 2` and the frictionless employment at `a = 1` is
  `N^R(1) = 1/4`. Along every equilibrium path at `a = 1`, employment tends to `1/4`, jobs are
  rationed and rationing unemployment is `3/4`.
* At the threshold `a = a^R = 2`, the formula gives `N^R(2) = 1`: the bound `a < a^R` cannot be
  dropped from the claim `N^R(a) < 1`.
-/

open Filter Topology Set MathlibExt.Economics.JobRationing

namespace DomainsTest.Economics.JobRationing

private theorem hasDerivAt_f (θ : ℝ) (hθ : 0 ≤ θ) :
    HasDerivAt (fun x : ℝ => x / (1 + x)) (1 / (1 + θ) ^ 2) θ := by
  have hne : (1 : ℝ) + θ ≠ 0 := by linarith
  have h := (hasDerivAt_id' θ).div ((hasDerivAt_id' θ).const_add 1) hne
  convert h using 1
  field_simp
  ring

/-- The matching environment `f(θ) = θ/(1 + θ)` with `s = δ = 1/2`. -/
noncomputable def env : Environment where
  f θ := θ / (1 + θ)
  s := 1 / 2
  δ := 1 / 2
  contDiffOn_f := contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun x hx => by
    have hx' : (0 : ℝ) ≤ x := hx
    change (1 : ℝ) + x ≠ 0
    linarith
  derivWithin_f_pos θ hθ := by
    rw [((hasDerivAt_f θ hθ).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 θ hθ)]
    have : (0 : ℝ) ≤ θ := hθ
    positivity
  f_zero := by simp
  tendsto_f := by
    have h : Tendsto (fun θ : ℝ => 1 - (1 + θ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _
        tendsto_id))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with θ hθ
    field_simp
    ring
  contDiffOn_q := (contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun x hx => by
      simp only [id, mem_Ioi] at hx ⊢
      linarith).div contDiffOn_id fun x hx => (ne_of_gt (show (0 : ℝ) < x from hx))
  q_pos θ hθ := by
    have : (0 : ℝ) < θ := hθ
    positivity
  antitoneOn_q := by
    intro x hx y hy hxy
    have hx' : (0 : ℝ) < x := hx
    have hy' : (0 : ℝ) < y := hy
    have ex : x / (1 + x) / x = 1 / (1 + x) := by field_simp
    have ey : y / (1 + y) / y = 1 / (1 + y) := by field_simp
    simp only
    rw [ex, ey]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  s_mem := by norm_num
  δ_mem := by norm_num

example : env.beveridge 1 = 2 / 3 := by
  simp only [Environment.beveridge, env]
  norm_num

theorem rpow_one_sixteenth : (1 / 16 : ℝ) ^ ((1 : ℝ) / 2 - 1) = 4 := by
  have h16 : (1 / 16 : ℝ) = (4 : ℝ) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h16, ← Real.rpow_mul (by norm_num)]
  norm_num

example : env.IsEquilibrium (.rationing (1 / 2) 1 0) 1 (40 / 31) (1 / 30) (1 / 16) := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, one_pos, ⟨le_rfl, one_pos⟩⟩, one_pos, by norm_num,
    by norm_num, ?_, ?_⟩
  · simp only [Environment.beveridge, env]
    norm_num
  · change 1 / 2 * (1 / 16 : ℝ) ^ ((1 : ℝ) / 2 - 1) - 1 * (1 : ℝ) ^ ((0 : ℝ) - 1) =
      40 / 31 * env.kappa / env.vacancyFilling (1 / 30)
    rw [rpow_one_sixteenth, Real.one_rpow]
    simp only [Environment.kappa, Environment.vacancyFilling, env]
    norm_num

example : rationingThreshold (1 / 2) 1 0 = 2 := by
  simp only [rationingThreshold]
  norm_num

theorem rationingEmployment_one : rationingEmployment (1 / 2) 1 0 1 = 1 / 4 := by
  simp only [rationingEmployment, Real.one_rpow, mul_one]
  rw [show (1 : ℝ) / (1 - 1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

example (P : env.EquilibriumPath (.rationing (1 / 2) 1 0) 1) :
    Tendsto P.N (𝓝[>] 0) (𝓝 (1 / 4)) ∧ P.IsRationed ∧ P.rationingUnemployment = 3 / 4 := by
  have h := (env.rationing_limit (α := 1 / 2) (w₀ := 1) (γ := 0) (a := 1) ⟨by norm_num, by norm_num⟩
    one_pos ⟨le_rfl, one_pos⟩ one_pos (by
      simp only [rationingThreshold]
      norm_num)).2 P
  rw [rationingEmployment_one] at h
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2]
  norm_num

example : rationingEmployment (1 / 2) 1 0 2 = 1 := by
  simp only [rationingEmployment]
  rw [show (1 : ℝ) / (1 - 1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show ((1 : ℝ) - 0) / (1 - 1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

end DomainsTest.Economics.JobRationing
