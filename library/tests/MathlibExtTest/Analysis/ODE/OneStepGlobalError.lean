/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.OneStepGlobalError

/-! # Tests for the one-step global error bound -/

namespace MathlibExtTest.Analysis.ODE.OneStepGlobalError

open Set Real

private def quadratic (t : ℝ) : ℝ := 1 + (t - 2) ^ 2

private def increment (t _ _ : ℝ) : ℝ := 2 * (t - 2)

private def iterates (a h : ℝ) (k : ℕ) : ℝ := a + (k : ℝ) * ((k : ℝ) - 1) * h ^ 2

private lemma iterates_step (a h : ℝ) (k : ℕ) :
    iterates a h (k + 1) = iterates a h k + h • increment (2 + (k : ℝ) * h) (iterates a h k) h := by
  simp only [iterates, increment, Nat.cast_add, Nat.cast_one, smul_eq_mul]
  ring

-- Each step adds exactly h² of signed defect, independently of the input state.
private lemma quadratic_defect (t h : ℝ) :
    quadratic (t + h) - quadratic t - h • increment t (quadratic t) h = h ^ 2 := by
  simp only [quadratic, increment, smul_eq_mul]
  ring

-- On [2, 3], two half-steps have total defect 1/2. A unit initial mismatch contributes
-- another 1 even when the increment has Lipschitz constant zero.
example : ‖quadratic 3 - iterates 1 (1 / 2) 2‖ = 1 / 2 ∧
    ‖quadratic 3 - iterates 0 (1 / 2) 2‖ = 3 / 2 := by
  norm_num [quadratic, iterates, Real.norm_eq_abs]

-- Four quarter-steps on the same horizon halve the exact-start error.
example : ‖quadratic 3 - iterates 1 (1 / 4) 4‖ = 1 / 4 := by
  norm_num [quadratic, iterates, Real.norm_eq_abs]

-- Use the theorem for the same quadratic at every admissible step size, with an exact start.
example {h : ℝ} (hh : h ∈ Ioc 0 1) (n : ℕ) (hn : (n : ℝ) * h ≤ 1) :
    ‖quadratic (2 + (n : ℝ) * h) - iterates 1 h n‖ ≤ h := by
  have bound := ODE.one_step_global_error_le (y := quadratic) (Ψ := increment)
    (Y := iterates 1 h) (t₀ := 2) (h₀ := 1) (L := 0) (C := 1)
    (by norm_num : (0 : ℝ) ≤ 1) zero_le_one hh
    (fun t _ _ _ ↦ LipschitzWith.const (2 * (t - 2)))
    (fun k _ ↦ iterates_step 1 h k)
    (fun k _ ↦ by
      rw [show 2 + ((k + 1 : ℕ) : ℝ) * h = (2 + (k : ℝ) * h) + h by push_cast; ring,
        quadratic_defect, Real.norm_of_nonneg (sq_nonneg h)]
      simp)
    n hn
  simpa [quadratic, iterates] using bound

-- With zero defects, y=0 and increment u ↦ u, two half-steps amplify the unit mismatch.
-- The expected value distinguishes the exponential term from an unamplified initial error.
private noncomputable def growing (k : ℕ) : ℝ := (3 / 2) ^ k

example : ‖(0 : ℝ) - growing 0‖ = 1 ∧ ‖(0 : ℝ) - growing 2‖ = 9 / 4 := by
  norm_num [growing, Real.norm_eq_abs]

example : ‖(0 : ℝ) - growing 2‖ ≤ exp 1 := by
  have bound := ODE.one_step_global_error_le (y := fun _ ↦ (0 : ℝ))
    (Ψ := fun _ u _ ↦ u) (Y := growing) (t₀ := 0) (h₀ := 1 / 2) (h := 1 / 2) (L := 1)
    (C := 0) (by norm_num : (0 : ℝ) ≤ 1) le_rfl (by norm_num [mem_Ioc])
    (fun _ _ _ _ ↦ LipschitzWith.id)
    (fun k _ ↦ by simp only [growing, pow_succ, smul_eq_mul]; ring)
    (fun _ _ ↦ by simp) 2 (by norm_num)
  simpa [growing] using bound

-- With y=0 and Ψ(t,u;s)=u-s, two half-steps from 0 go through -1/4 to -5/8.
-- Each defect has magnitude 1/4, and the final error exceeds the unamplified sum 1/2.
private def shiftedIncrement (_ u s : ℝ) : ℝ := u - s

private noncomputable def shiftedIterates (k : ℕ) : ℝ := (1 / 2) * (1 - (3 / 2) ^ k)

example : shiftedIterates 1 = -(1 / 4) ∧ ‖(0 : ℝ) - shiftedIterates 2‖ = 5 / 8 ∧
    (1 / 2 : ℝ) < ‖(0 : ℝ) - shiftedIterates 2‖ := by
  norm_num [shiftedIterates, Real.norm_eq_abs]

example : ‖(0 : ℝ) - shiftedIterates 2‖ ≤ exp 1 * (1 / 2) := by
  have bound := ODE.one_step_global_error_le (y := fun _ ↦ (0 : ℝ))
    (Ψ := shiftedIncrement) (Y := shiftedIterates) (t₀ := 0) (D := 1) (h₀ := 1 / 2)
    (h := 1 / 2) (L := 1) (C := 1) zero_le_one zero_le_one (by norm_num [mem_Ioc])
    (fun _ _ s _ ↦ LipschitzWith.of_dist_le_mul fun u v ↦ by
      simp [shiftedIncrement, dist_eq_norm, sub_sub_sub_cancel_right])
    (fun k _ ↦ by simp only [shiftedIterates, shiftedIncrement, pow_succ, smul_eq_mul]; ring)
    (fun _ _ ↦ by norm_num [shiftedIncrement, smul_eq_mul, Real.norm_eq_abs])
    2 (by norm_num)
  simpa [shiftedIterates] using bound

-- The zero horizon uses just the prescribed starting value, which need not be exact.
private lemma zero_horizon_error : ‖quadratic 2 - iterates 0 (1 / 2) 0‖ = 1 := by
  norm_num [quadratic, iterates, Real.norm_eq_abs]

example : ‖quadratic 2 - iterates 0 (1 / 2) 0‖ ≤ 1 := by
  have bound := ODE.one_step_global_error_le (y := quadratic) (Ψ := increment)
    (Y := iterates 0 (1 / 2)) (t₀ := 2) (D := 0) (h₀ := 1 / 2) (h := 1 / 2) (L := 0) (C := 0)
    le_rfl le_rfl (by norm_num [mem_Ioc])
    (fun t _ _ _ ↦ LipschitzWith.const (2 * (t - 2)))
    (fun k hk ↦ (not_lt_of_ge hk (by positivity)).elim)
    (fun k hk ↦ (not_lt_of_ge hk (by positivity)).elim) 0 (by norm_num)
  simpa only [Nat.cast_zero, zero_mul, add_zero, NNReal.coe_zero, exp_zero, one_mul,
    zero_horizon_error] using bound

end MathlibExtTest.Analysis.ODE.OneStepGlobalError
