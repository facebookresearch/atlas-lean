/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.ThetaMethodGlobalError
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Tests for `MathlibExt.Analysis.ODE.thetaMethod_global_error_le`.

* Explicit Euler (`θ = 0`) for `y' = y` on `[0, X]` from `y(0) = 1`, with iterates `(1 + h)ⁿ` and
  exact solution `exp`, satisfies every hypothesis, so the bound applies to it.
* The trapezium rule (`θ = 1/2`) for the same equation, with iterates
  `((1 + h/2) / (1 - h/2))ⁿ` and `h < 2`, satisfies every hypothesis too.
* For the trapezium rule the `M₂` term of the bound vanishes. -/

open Set MathlibExt.Analysis.ODE

namespace MathlibExtTest.Analysis.ODE.ThetaMethodGlobalError

-- Explicit Euler for `y' = y`: the iterates `(1 + h)ⁿ` form a θ-method run with `θ = 0`.
example (X : ℝ) (hX : 0 < X) (N : ℕ) (hN : 0 < N) :
    MetaMathlibExt.ODE.IsThetaMethodRun (fun _ y => y) 0 0 X N 1
      (fun n => (1 + (X - 0) / N) ^ (n : ℕ)) := by
  refine ⟨le_rfl, zero_le_one, hX, hN, by simp, fun n => ?_⟩
  simp only [MetaMathlibExt.ODE.IsThetaStep, smul_eq_mul, Fin.val_succ, Fin.val_castSucc]
  ring

-- The bound for explicit Euler applied to `y' = y`, `y(0) = 1`, at every mesh point.
example (X : ℝ) (hX : 0 < X) (N : ℕ) (hN : 0 < N) (n : Fin (N + 1)) :
    |Real.exp (0 + n * ((X - 0) / N)) - (1 + (X - 0) / N) ^ (n : ℕ)| ≤
      |Real.exp 0 - 1| * Real.exp (1 * ((n : ℝ) * ((X - 0) / N) / (1 - 0 * 1 * ((X - 0) / N)))) +
        (X - 0) / N / 1 * (|1 / 2 - 0| *
            sSup ((fun x => |iteratedDerivWithin 2 Real.exp (Icc 0 X) x|) '' Icc 0 X) +
          (X - 0) / N / 3 *
            sSup ((fun x => |iteratedDerivWithin 3 Real.exp (Icc 0 X) x|) '' Icc 0 X)) *
          (Real.exp (1 * ((n : ℝ) * ((X - 0) / N) / (1 - 0 * 1 * ((X - 0) / N)))) - 1) := by
  refine thetaMethod_global_error_le (f := fun _ y => y)
    (u := fun n => (1 + (X - 0) / N) ^ (n : ℕ)) ?_ rfl one_pos ?_
    Real.contDiff_exp.contDiffOn (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (by norm_num) n
  · refine ⟨le_rfl, zero_le_one, hX, hN, by simp, fun k => ?_⟩
    simp only [MetaMathlibExt.ODE.IsThetaStep, smul_eq_mul, Fin.val_succ, Fin.val_castSucc]
    ring
  · intro x _ a b
    simp

-- The trapezium rule for `y' = y`, with `h < 2`: the bound applies at every mesh point.
example (X : ℝ) (hX : 0 < X) (N : ℕ) (hN : 0 < N) (hXN : (X - 0) / N < 2) (n : Fin (N + 1)) :
    |Real.exp (0 + n * ((X - 0) / N)) -
        ((1 + (X - 0) / N / 2) / (1 - (X - 0) / N / 2)) ^ (n : ℕ)| ≤
      |Real.exp 0 - 1| *
          Real.exp (1 * ((n : ℝ) * ((X - 0) / N) / (1 - 1 / 2 * 1 * ((X - 0) / N)))) +
        (X - 0) / N / 1 * (|1 / 2 - 1 / 2| *
            sSup ((fun x => |iteratedDerivWithin 2 Real.exp (Icc 0 X) x|) '' Icc 0 X) +
          (X - 0) / N / 3 *
            sSup ((fun x => |iteratedDerivWithin 3 Real.exp (Icc 0 X) x|) '' Icc 0 X)) *
          (Real.exp (1 * ((n : ℝ) * ((X - 0) / N) / (1 - 1 / 2 * 1 * ((X - 0) / N)))) - 1) := by
  have hne : 1 - (X - 0) / N / 2 ≠ 0 := by linarith
  refine thetaMethod_global_error_le (f := fun _ y => y)
    (u := fun n => ((1 + (X - 0) / N / 2) / (1 - (X - 0) / N / 2)) ^ (n : ℕ)) ?_ rfl one_pos ?_
    Real.contDiff_exp.contDiffOn (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (by linarith) n
  · have hr : (1 + (X - 0) / N / 2) / (1 - (X - 0) / N / 2) * (1 - (X - 0) / N / 2) =
        1 + (X - 0) / N / 2 := div_mul_cancel₀ _ hne
    refine ⟨by norm_num, by norm_num, hX, hN, by simp, fun k => ?_⟩
    simp only [MetaMathlibExt.ODE.IsThetaStep, smul_eq_mul, Fin.val_succ, Fin.val_castSucc,
      pow_succ]
    linear_combination ((1 + (X - 0) / N / 2) / (1 - (X - 0) / N / 2)) ^ (k : ℕ) * hr
  · intro x _ a b
    simp

-- For the trapezium rule the second-derivative term of the bound is zero.
example (e₀ E h L M₂ M₃ : ℝ) :
    e₀ * E + h / L * (|1 / 2 - 1 / 2| * M₂ + h / 3 * M₃) * (E - 1) =
      e₀ * E + h / L * (h / 3 * M₃) * (E - 1) := by
  norm_num

end MathlibExtTest.Analysis.ODE.ThetaMethodGlobalError
