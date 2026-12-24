/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.FunctionalAnalysis.ExponentialDefectThreshold
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.NormNum

open Real Set ExponentialEquation

-- Lebl's exponential normalization is the zero-defect case.
example {f : ℝ → ℝ} (hc : Continuous f) (h₁ : f 1 = exp 1)
    (h : ∀ x y, f (x + y) = f x * f y) : f = exp := by
  have hv : 1 < exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have he := (forall_eq_exp_of_normalized_defect_iff hv (δ := 0) le_rfl).mpr
    (mul_pos (exp_pos 1) (sub_pos.mpr hv)) f hc h₁ (fun x y => by rw [h]; simp)
  funext x; simpa using he x

-- The logarithmic half of the exercise: compose with exp to obtain a continuous additive map.
example {L : ℝ → ℝ} (hc : ContinuousOn L (Ioi 0)) (h₁ : L (exp 1) = 1)
    (h : ∀ x y, 0 < x → 0 < y → L (x * y) = L x + L y) : EqOn L log (Ioi 0) := by
  let A : ℝ →+ ℝ := AddMonoidHom.mk' (fun x => L (exp x)) (fun x y => by
    rw [exp_add, h _ _ (exp_pos x) (exp_pos y)])
  have ha : Continuous A := hc.comp_continuous continuous_exp exp_pos
  intro x hx
  have he := map_real_smul A ha (log x) (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at he
  change L (exp (log x)) = log x * L (exp 1) at he
  simpa only [exp_log hx, h₁, mul_one] using he

-- One value above the bound forces exactness, even with no continuity assumption.
example {f : ℕ → ℝ} (h : ∀ m n, ‖f (m + n) - f m * f n‖ ≤ 2) (hx : 2 < ‖f 7‖) :
    ∀ m n, f (m + n) = f m * f n := by
  rcases bounded_or_exact_of_defect (by norm_num) h with hb | he
  · have h₇ := hb 7
    have hs : Real.sqrt (1 + 4 * (2 : ℝ)) = 3 := by
      rw [show 1 + 4 * (2 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs] at h₇; linarith
  · exact he

-- Comparison with a strictly positive defect, not just the exact equation: at f(1)=2 an
-- error of one still forces the same exponential on the whole real line.
example {f : ℝ → ℝ} (hc : Continuous f) (h₁ : f 1 = 2)
    (hd : ∀ x y, |f (x + y) - f x * f y| ≤ 1) : ∀ x, f x = exp (log 2 * x) :=
  (forall_eq_exp_of_normalized_defect_iff (by norm_num : (1 : ℝ) < 2) zero_le_one).mpr
    (by norm_num) f hc h₁ hd

-- The constant 2 attains the bound in the first theorem at δ=2 without being multiplicative.
example : let f : ℕ → ℝ := fun _ => 2
    (∀ m n, ‖f (m + n) - f m * f n‖ = 2) ∧ f (1 + 1) ≠ f 1 * f 1 := by
  norm_num [Real.norm_eq_abs]

-- At the exact cutoff for v=2 the universal conclusion fails.
example : ¬ (∀ f : ℝ → ℝ, Continuous f → f 1 = 2 →
    (∀ x y, |f (x + y) - f x * f y| ≤ 2) → ∀ x, f x = exp (log 2 * x)) := by
  rw [forall_eq_exp_of_normalized_defect_iff (by norm_num) (by norm_num)]; norm_num
