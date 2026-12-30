/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.PositiveSideFrobenius
import Mathlib.Tactic.NormNum

open Filter Polynomial
open MathlibExt.Analysis.ODE.PositiveSideFrobenius
open MathlibExt.Analysis.Series.RiemannRearrangementWanted (OrderedHasSum)

-- The normalized equation can be ordinary even though the leading polynomial vanishes.
example : IsRegularSingular X 0 0 := by
  refine ⟨X_ne_zero, eval_X, ⟨0, ?_⟩, ⟨0, ?_⟩⟩ <;> simp

-- With a simple zero of P, no constant term from R enters the indicial equation.
example : indicialPolynomial X 1 1 = X * (X - 1) + X := by
  simp [indicialPolynomial, coeff_X_pow]

-- With a double zero the same R contributes its constant coefficient.
example : indicialPolynomial (X ^ 2) 0 1 = X * (X - 1) + 1 := by
  simp [indicialPolynomial, coeff_X_pow]

example {x : ℝ} (hx : 0 < x) (r : ℂ) : (x : ℂ) ^ r = Complex.exp (r * Real.log x) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, mul_comm]

-- A convergent constant series gives a nonzero solution of x y'' = 0.
example : IsFrobeniusSolution X 0 0 0 (fun _ ↦ 1) := by
  refine ⟨X_ne_zero, (fun k ↦ if k = 0 then 1 else 0), (fun _ ↦ 1), by simp,
    1, zero_lt_one, ⟨1 / 2, by norm_num [Set.mem_Ioo], one_ne_zero⟩, ?_, ?_⟩
  · intro x _
    constructor <;> unfold OrderedHasSum <;> refine tendsto_const_nhds.congr' ?_ <;>
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn <;>
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn) (by
        intro k _ hk
        simp [hk])] <;> simp
  · intro x _
    simp [deriv_const', differentiableAt_const]
