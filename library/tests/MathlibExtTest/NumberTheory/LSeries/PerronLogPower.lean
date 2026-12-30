/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.PerronLogPower

open MetaMathlibExt Polynomial

-- The cutoffs and the starting height impose no extra positivity hypotheses on the data.
example : ∃ P : ℝ[X], ∀ η : ℝ, 1 ≤ η → ∃ D T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    (∫ u in (1 : ℝ)..T, (0 - u * P.eval (Real.log u)) ^ 2) ≤
      D * T ^ (2 * (1 / 2 : ℝ) + 1) * Real.exp (2 * η * Real.log T / Real.log (Real.log T)) := by
  have h := Perron.exists_mean_square_log_power (a := fun _ => 0) (b := 1 / 2) (c := 2)
    (F := fun _ => 0) (G := fun _ => 0) (d := 0) (B := 0) (K := 0) (C := 0) (θ := 0)
    (A := 0) (J := 0) (U := 0) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl
    zero_lt_one (fun n => by simp; positivity) (fun _ _ => differentiableAt_const _)
    (by simp) (by simp) (by simp) (by simp [LSeries, LSeries.term]) (by simp)
  simpa only [Finset.sum_const_zero] using h
