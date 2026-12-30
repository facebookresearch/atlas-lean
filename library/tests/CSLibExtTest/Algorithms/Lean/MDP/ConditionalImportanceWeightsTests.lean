/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ConditionalImportanceWeights

/-!
# Tests for conditional importance weights

* Two trajectories with behaviour law `(1/2, 1/2)` and target law `(3/4, 1/4)`: the full ratio is
  `(3/2, 1/2)`, and with the return `(2, 0)` the weighted return has expectation `3/2` under the
  behaviour law, the expected return under the target law.
* The sum example with `μ₀ = (1/2, 1/2)`, `π₀ = (3/4, 1/4)` and `ν = (1/2, 1/2)`: the per-decision
  estimate has variance `0` and the marginalized one has variance `9/8 + 1/8 - 1 = 1/4`.
-/

open MathlibExt.Probability.FiniteProbability

namespace Cslib.Algorithms.Lean.MarkovDecision.ConditionalImportanceWeights

/-! ### Two trajectories -/

-- The full ratio at the first trajectory is `3/2`.
example : condWeight (![3 / 4, 1 / 4] : Fin 2 → ℝ) ![1 / 2, 1 / 2] id 0 = 3 / 2 := by
  simp [condWeight, fiberMass]
  norm_num

-- The weighted return is unbiased: both expectations are `3/2`.
example : expectation (![1 / 2, 1 / 2] : Fin 2 → ℝ)
      (fun ω ↦ condWeight ![3 / 4, 1 / 4] ![1 / 2, 1 / 2] id ω * ![2, 0] ω) = 3 / 2 ∧
    expectation (![3 / 4, 1 / 4] : Fin 2 → ℝ) ![2, 0] = 3 / 2 := by
  constructor
  · rw [(condWeight_unbiased_variance_le (B := Fin 2) (B' := Fin 2)
      (fun ω ↦ by fin_cases ω <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
      (fun ω h ↦ by fin_cases ω <;> simp at h) _).1 id fun _ _ h ↦ congrArg _ h]
    simp [expectation, Fin.sum_univ_two]
    norm_num
  · simp [expectation, Fin.sum_univ_two]
    norm_num

/-! ### The sum example -/

-- The marginalized estimate has variance `1/4`, the per-decision one `0`.
example :
    variance (productMass (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1 / 2, 1 / 2]) (fun ω ↦
        condWeight (productMass ![3 / 4, 1 / 4] ![1 / 2, 1 / 2])
          (productMass ![1 / 2, 1 / 2] ![1 / 2, 1 / 2]) Prod.fst ω * (-1) +
        condWeight (productMass ![3 / 4, 1 / 4] ![1 / 2, 1 / 2])
          (productMass ![1 / 2, 1 / 2] ![1 / 2, 1 / 2]) id ω * 1) = 0 ∧
    variance (productMass (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1 / 2, 1 / 2]) (fun ω ↦
        condWeight (productMass ![3 / 4, 1 / 4] ![1 / 2, 1 / 2])
          (productMass ![1 / 2, 1 / 2] ![1 / 2, 1 / 2]) Prod.fst ω * (-1) +
        condWeight (productMass ![3 / 4, 1 / 4] ![1 / 2, 1 / 2])
          (productMass ![1 / 2, 1 / 2] ![1 / 2, 1 / 2]) Prod.snd ω * 1) = 1 / 4 := by
  have h := marginalizedWeights_sum_variance (A := Fin 2) (μ₀ := ![1 / 2, 1 / 2])
    (π₀ := ![3 / 4, 1 / 4]) (ν := ![1 / 2, 1 / 2])
    (fun a ↦ by fin_cases a <;> norm_num) (fun a ↦ by fin_cases a <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num) (by simp [Fin.sum_univ_two]; norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)
    (fun h ↦ by have := congrFun h 0; norm_num at this)
  refine ⟨h.2.1, ?_⟩
  rw [h.2.2.1]
  simp [Fin.sum_univ_two]
  norm_num

end Cslib.Algorithms.Lean.MarkovDecision.ConditionalImportanceWeights
