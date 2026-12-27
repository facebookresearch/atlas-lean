/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KusminLandau

/-! # Tests for the Kusmin–Landau inequality -/

open Real Finset

-- At the endpoint δ = 1/2 the exponential sum alternates, and its upper bound is one.
example (N : ℕ) :
    ‖∑ j ∈ range (N + 1), Complex.exp (2 * (π : ℂ) * Complex.I * (((j : ℝ) / 2 : ℝ) : ℂ))‖ ≤ 1 := by
  have step (j : ℕ) : ((j + 1 : ℕ) : ℝ) / 2 - (j : ℝ) / 2 = 1 / 2 := by push_cast; ring
  have h := Real.kusmin_landau (N := N) (a := fun j ↦ (j : ℝ) / 2) (δ := 1 / 2)
    (by norm_num) le_rfl (fun j _ k _ _ ↦ by simp only [step, le_refl])
    (fun j _ ↦ by rw [step]; constructor <;> norm_num)
  rwa [show π * (1 / 2) / 2 = π / 4 by ring, cot_eq_cos_div_sin, cos_pi_div_four,
    sin_pi_div_four, div_self (by positivity)] at h
