/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.GrowthFactorStemCell
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the stem cell–growth factor delay model

With $\delta = 0$, $\mu = k = 1$, differentiation flux $g(Q) = Q$, feedback $f(M) = 1/(1 + M)$ and
re-entry rate $\beta(Q, E) = 4E/(1 + Q)$, the parameters are admissible for every apoptosis rate
$\gamma \ge 0$ and cycle duration $\tau \ge 0$, with $g'(0) = 1$ and $\beta_0 = 4$. Without
apoptosis the positive steady state is $(1, 1, 1/2)$; with $\gamma = \tau = 1$ the condition
$1 < 4(2e^{-1} - 1)$ fails and only the trivial steady state remains.
-/

namespace DomainsTest.Biology.Dynamics.GrowthFactorStemCell

open Set Filter Topology Domains.Biology.Dynamics.GrowthFactorStemCell

-- The example parameters, with apoptosis rate `γ` and cycle duration `τ`.
noncomputable def P₀ (γ τ : ℝ) : Params where
  death := 0
  clearance := 1
  degradation := 1
  apoptosis := γ
  delay := τ
  differentiation := id
  feedback M := 1 / (1 + M)
  reentry Q E := 4 * E / (1 + Q)

theorem admissible_P₀ {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) : (P₀ γ τ).Admissible where
  death_nonneg := le_rfl
  clearance_pos := one_pos
  degradation_pos := one_pos
  apoptosis_nonneg := hγ
  delay_nonneg := hτ
  contDiffOn_differentiation := contDiff_id.contDiffOn
  differentiation_zero := rfl
  differentiation_pos _ hQ := hQ
  monotoneOn_differentiation_div a ha b hb _ := by
    simp [P₀, div_self (ne_of_gt ha), div_self (ne_of_gt hb)]
  contDiffOn_feedback :=
    contDiffOn_const.div (contDiffOn_const.add contDiffOn_id) fun M hM ↦ by
      simp only [mem_Ici] at hM; positivity
  feedback_pos M hM := by simp only [P₀]; positivity
  antitoneOn_feedback := StrictAntiOn.antitoneOn fun a ha b hb hab => by
    simp only [mem_Ici] at ha hb
    simp only [P₀]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  tendsto_feedback :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
  contDiffOn_reentry := by
    change ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ 4 * p.2 / (1 + p.1)) _
    exact (contDiffOn_const.mul contDiffOn_snd).div (contDiffOn_const.add contDiffOn_fst)
      fun p hp ↦ by simp only [mem_prod, mem_Ici] at hp; linarith [hp.1]
  monotoneOn_reentry Q hQ := StrictMonoOn.monotoneOn fun a _ b _ hab => by
    simp only [P₀]
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  reentry_zero Q _ := by simp [P₀]
  strictAntiOn_reentry E hE a ha b hb hab := by
    simp only [mem_Ici] at ha hb
    simp only [P₀]
    exact div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
  tendsto_reentry := by
    have h := (tendsto_const_nhds (x := (4 : ℝ))).div_atTop
      ((tendsto_atTop_add_const_left _ 1 tendsto_id).atTop_mul_atTop₀
        (tendsto_atTop_add_const_left _ 1 tendsto_id))
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with Q hQ
    simp only [P₀, id]
    field_simp

-- The right derivative of `g(Q) = Q` at `0` is `1`.
theorem derivWithin_P₀ (γ τ : ℝ) : derivWithin (P₀ γ τ).differentiation (Ici 0) 0 = 1 :=
  derivWithin_id _ _ (uniqueDiffWithinAt_Ici 0)

-- The re-entry rate at the trivial steady state is `4`.
theorem beta0_P₀ (γ τ : ℝ) : (P₀ γ τ).beta0 = 4 := by norm_num [Params.beta0_eq, P₀]

-- Without apoptosis a positive steady state exists.
example (τ : ℝ) (hτ : 0 ≤ τ) : ∃ Q M E, 0 < Q ∧ (P₀ 0 τ).IsSteadyState Q M E := by
  rw [Params.exists_pos_isSteadyState_iff_of_apoptosis_eq_zero (admissible_P₀ le_rfl hτ) rfl,
    derivWithin_P₀, beta0_P₀]
  norm_num [P₀]

-- Without apoptosis the positive steady state is `(1, 1, 1/2)`.
example (τ : ℝ) (hτ : 0 ≤ τ) : (P₀ 0 τ).IsSteadyState 1 1 (1 / 2) := by
  rw [(admissible_P₀ le_rfl hτ).isSteadyState_iff_of_pos one_pos]
  norm_num [P₀]

-- With `γ = τ = 1` only the trivial steady state remains.
example (Q M E : ℝ) :
    (P₀ 1 1).IsSteadyState Q M E ↔ Q = 0 ∧ M = 0 ∧ E = 1 / (1 + 0) / 1 := by
  refine Params.isSteadyState_iff_of_le (admissible_P₀ zero_le_one zero_le_one) ?_
  rw [derivWithin_P₀, beta0_P₀]
  have he : Real.exp (-1) < 5 / 8 := by
    rw [Real.exp_neg]
    have := Real.exp_one_gt_d9
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  simp only [P₀, mul_one]
  linarith

end DomainsTest.Biology.Dynamics.GrowthFactorStemCell
