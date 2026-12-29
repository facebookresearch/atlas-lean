/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.PatternFormation.GrowingDomain

open Biology.GrowingDomain Set MeasureTheory

-- An undeformed material line has unit stretch.
example (X : Fin 1 → ℝ) : density id X = 1 := by
  rw [density, Matrix.det_fin_one]
  simp [metric, dotProduct]

-- Constant concentrations have zero diffusion even for variable stretch.
example (x : (Fin 1 → ℝ) → Fin 1 → ℝ) (c : ℝ) (X : Fin 1 → ℝ) :
    laplacian x (fun _ => c) X = 0 := by
  simp [laplacian_one]

-- Without a source, the loss of concentration exactly offsets exponential growth.
example (t : ℝ) : HasDerivAt (fun s => Real.exp s * Real.exp (-s)) 0 t := by
  have h := massBalance_iff (μ := Real.exp) (u := fun s => Real.exp (-s))
    (Real.differentiableAt_exp) (by fun_prop) (Real.exp_pos t) 0
  simp only [mul_zero, Real.log_exp, deriv_id'', mul_one, zero_sub] at h
  apply h.mpr
  simpa using (hasDerivAt_id' t).neg.exp

-- The initial-time integral has no length.
example : (1 : ℝ) = Real.exp (∫ _r in (0 : ℝ)..0, (0 : ℝ)) := by
  exact density_eq_exp_integral (μ := fun _ => 1) (s := fun _ => 0) rfl one_pos
    (fun r _ => hasDerivAt_const r _) intervalIntegrable_const
