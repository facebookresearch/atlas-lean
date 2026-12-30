/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.StochasticApproximation.DriftingMean

/-!
# Tests for following a drifting mean

* With `q = σ² = 1` the best constant step is `(√5 - 1) / 2`, and its limit error is the same
  number.
* One step by hand: from `S_0 = 1` with `q = σ² = 1` and the step `1/2`, `S_1 = 3/4`.
* Without drift, the steps `1, 1/2` give `S_2 = σ² / 2`.
* An orthogonal system on `ℕ` with the counting measure satisfies all the hypotheses of the first
  theorem with `q = σ² = 1`.
-/

namespace Cslib.MachineLearning.StochasticApproximation.DriftingMean

-- With `q = σ² = 1` the best step is `(√5 - 1) / 2`.
example : bestStep 1 1 = (√5 - 1) / 2 := by
  simp only [bestStep]
  norm_num

-- Its limit error is `(√5 - 1) / 2`.
example : steadyError 1 1 (bestStep 1 1) = (√5 - 1) / 2 := by
  rw [(errorRec_best_step one_pos one_pos).2.1]
  simp only [bestStep]
  norm_num

-- One step by hand: `S_1 = (1/2)² (1 + 1) + (1/2)² = 3/4`.
example : errorRec 1 1 (fun _ ↦ 1 / 2) 1 1 = 3 / 4 := by
  simp only [errorRec]
  norm_num

-- Without drift, the steps `1, 1/2` give `S_2 = σ² / 2`.
example (σ2 S₀ : ℝ) : errorRec 0 σ2 (fun t ↦ 1 / ((t : ℝ) + 1)) S₀ 2 = σ2 / 2 := by
  have h := ((errorRec_constant_harmonic 0 σ2 S₀).2.2 rfl).2 1
  rw [show (1 + 1 : ℕ) = 2 from rfl] at h
  rw [h]
  norm_num

/-! ### An orthogonal system -/

open MeasureTheory in
-- On `ℕ` with the counting measure, take the indicator of the point `2 t` as the drift of step `t`
-- and the indicator of `2 t + 1` as its noise.
example (α : ℕ → ℝ) (t : ℕ) :
    ∫ ω, (trackingEstimate 0 0 (fun t ↦ Pi.single (2 * t) 1)
        (fun t ↦ Pi.single (2 * t + 1) 1) α t ω -
      driftingMean 0 (fun t ↦ Pi.single (2 * t) 1) t ω) ^ 2 ∂(Measure.count : Measure ℕ) =
      errorRec 1 1 α 0 t := by
  -- The error of step `t` vanishes at the points `ω ≥ 2 t`.
  have hz : ∀ t ω : ℕ, 2 * t ≤ ω →
      trackingEstimate 0 0 (fun t ↦ Pi.single (2 * t) 1)
        (fun t ↦ Pi.single (2 * t + 1) 1) α t ω = 0 ∧
      driftingMean (0 : ℕ → ℝ) (fun t ↦ Pi.single (2 * t) 1) t ω = 0 := by
    intro t
    induction t with
    | zero => intro ω _; simp [trackingEstimate, driftingMean]
    | succ t ih =>
      intro ω hω
      have h := ih ω (by omega)
      have h1 : ω ≠ 2 * t := by omega
      have h2 : ω ≠ 2 * t + 1 := by omega
      simp [trackingEstimate, driftingMean, h.1, h.2, h1, h2]
  have hs : ∀ n : ℕ, (Pi.single n 1 : ℕ → ℝ) = Set.indicator {n} fun _ ↦ 1 := by
    intro n; funext ω; by_cases h : ω = n <;> simp [h]
  have hL : ∀ n : ℕ, MemLp (Pi.single n 1 : ℕ → ℝ) 2 Measure.count := fun n ↦ by
    rw [hs]
    exact memLp_indicator_const 2 (measurableSet_singleton n).nullMeasurableSet 1
      (Or.inr (by simp))
  have hI : ∀ n : ℕ, ∫ ω, (Pi.single n 1 : ℕ → ℝ) ω ^ 2 ∂Measure.count = 1 := by
    intro n
    have e : (fun ω ↦ (Pi.single n 1 : ℕ → ℝ) ω ^ 2) = Set.indicator {n} fun _ ↦ (1 : ℝ) := by
      funext ω; by_cases h : ω = n <;> simp [h]
    rw [e, integral_indicator_const _ (measurableSet_singleton n)]
    simp [Measure.real]
  have h := integral_sq_trackingError (ν := (Measure.count : Measure ℕ)) (m₀ := 0) (μ₀ := 0)
    (w := fun t ↦ Pi.single (2 * t) 1) (ε := fun t ↦ Pi.single (2 * t + 1) 1) α
    MemLp.zero MemLp.zero (fun t ↦ hL _) (fun t ↦ hL _) (fun t ↦ hI _) (fun t ↦ hI _)
    (fun t ↦ integral_eq_zero_of_ae (.of_forall fun ω ↦ by
      by_cases h : ω = 2 * t <;> simp [h]))
    (fun t ↦ integral_eq_zero_of_ae (.of_forall fun ω ↦ by
      by_cases h : ω = 2 * t
      · have := hz t ω h.ge
        simp only [this.1, this.2, sub_zero, zero_mul, Pi.zero_apply]
      · simp [h]))
    (fun t ↦ integral_eq_zero_of_ae (.of_forall fun ω ↦ by
      by_cases h : ω = 2 * t + 1
      · have := hz t ω (by omega)
        simp only [this.1, this.2, sub_zero, zero_mul, Pi.zero_apply]
      · simp [h])) t
  simpa using h

end Cslib.MachineLearning.StochasticApproximation.DriftingMean
