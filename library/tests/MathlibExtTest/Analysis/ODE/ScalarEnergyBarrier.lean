/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.ScalarEnergyBarrier

namespace MathlibExtTest.Analysis.ODE.ScalarEnergyBarrier

open MathlibExt.Analysis.ODE.ScalarEnergyBarrier

-- On the whole half-line (`S = ⊤`), with `C = 1`, `λ = 3`, `ε = 1` (so `4 C ε = 4 < 9 = λ²`), the
-- zero energy satisfies every hypothesis and stays below the level `√(ε / C) = 1`.
example : ∀ τ : ℝ, 0 ≤ τ → (τ : EReal) < ⊤ → (fun _ : ℝ => (0 : ℝ)) τ < Real.sqrt (1 / 1) :=
  scalar_energy_barrier (S := ⊤) (C := 1) (lam := 3) (ε := 1) (by simp) continuousOn_const
    (fun _ _ _ => le_rfl) (by fun_prop) (fun τ _ _ => by simp) one_pos (by norm_num) one_pos
    (by norm_num) (by simp)

-- The level itself: the conclusion is the strict bound `E τ < √(ε / C)`, here for a finite `S`.
example (E : ℝ → ℝ) (hcont : ContinuousOn E {τ | 0 ≤ τ ∧ (τ : EReal) < (5 : ℝ)})
    (hnonneg : ∀ τ : ℝ, 0 ≤ τ → (τ : EReal) < (5 : ℝ) → 0 ≤ E τ)
    (hdiff : DifferentiableOn ℝ (fun τ => E τ ^ 2) {τ | 0 < τ ∧ (τ : EReal) < (5 : ℝ)})
    (hineq : ∀ τ : ℝ, 0 < τ → (τ : EReal) < (5 : ℝ) →
      deriv (fun t => E t ^ 2) τ ≤ 1 * E τ ^ 3 - 3 * E τ ^ 2 + 1 * E τ)
    (h0 : E 0 < Real.sqrt (1 / 1)) (τ : ℝ) (hτ : 0 ≤ τ) (hτ5 : τ < 5) : E τ < 1 := by
  have h := scalar_energy_barrier (S := (5 : ℝ)) (by norm_num) hcont hnonneg hdiff hineq one_pos
    (by norm_num) one_pos (by norm_num) h0 τ hτ (EReal.coe_lt_coe_iff.2 hτ5)
  simpa using h

end MathlibExtTest.Analysis.ODE.ScalarEnergyBarrier
