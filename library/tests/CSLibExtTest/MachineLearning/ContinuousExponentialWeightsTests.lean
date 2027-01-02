/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ContinuousExponentialWeights

/-!
# Tests for exponential weights over an infinite set of experts

* Finitely many experts: with `K ≥ 1` points and the uniform law, the second bound of
  `expWeights_regret_le` with `B = {i}` is the Hedge bound `log K / η + η n / 8` against expert `i`.
* Constant rewards: every law of exponential weights is `ν`, and the regret is exactly `0`.
* Dimension one: the tuned bound of `expWeights_regret_le_lipschitz` reads
  `1 + √(n log (n L) / 2)`.
* Boundary cases of this bound: for `n L ≤ 1` (in particular `L = 0` or `n = 0`) and for `d = 0`
  the tuned learning rate is `0`, and the bound is `1`.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.ContinuousExponentialWeights

/-! ### Finitely many experts -/

section Finite

variable {K : ℕ} [NeZero K]

-- The uniform law on `K` points.
private noncomputable def uniformLaw : Measure (Fin K) := (K : ℝ≥0∞)⁻¹ • Measure.count

private instance : IsProbabilityMeasure (uniformLaw (K := K)) := by
  constructor
  have hK : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne K
  simp [uniformLaw, Measure.count_univ, ENNReal.inv_mul_cancel hK (ENNReal.natCast_ne_top K)]

-- With `K` experts, the regret against expert `i` is at most `log K / η + η n / 8`.
example (f : ℕ → Fin K → ℝ) (hf01 : ∀ t x, 0 ≤ f t x ∧ f t x ≤ 1) {η : ℝ} (hη : 0 < η) (n : ℕ)
    (i : Fin K) :
    ∑ t ∈ range n, f t i - ∑ t ∈ range n, ∫ x, f t x ∂(expWeights uniformLaw η f t) ≤
      Real.log K / η + η * n / 8 := by
  have hK : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne K
  have hνi : uniformLaw {i} = (K : ℝ≥0∞)⁻¹ := by simp [uniformLaw]
  have hpos : 0 < uniformLaw {i} := by
    rw [hνi]; exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top K)
  have h := (expWeights_regret_le uniformLaw (fun t ↦ measurable_of_finite (f t)) hf01 hη n).2
    {i} hpos
  have havg : ⨍ x in {i}, ∑ t ∈ range n, f t x ∂uniformLaw = ∑ t ∈ range n, f t i := by
    rw [setAverage_eq, integral_singleton, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀, one_mul]
    rw [measureReal_def, hνi]
    simp [NeZero.ne K]
  have hlog : Real.log (1 / (uniformLaw {i}).toReal) = Real.log K := by
    rw [hνi, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div, inv_inv]
  rw [havg, hlog] at h
  exact h

end Finite

/-! ### Constant rewards -/

-- With rewards that do not depend on the expert, every law of exponential weights is `ν`, so the
-- regret is `0`.
example {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] (c : ℕ → ℝ)
    (η : ℝ) (n : ℕ) (x : X) :
    ∑ t ∈ range n, (fun t (_ : X) ↦ c t) t x -
      ∑ t ∈ range n, ∫ y, (fun t (_ : X) ↦ c t) t y ∂(expWeights ν η (fun t _ ↦ c t) t) = 0 := by
  have h : ∀ t, expWeights ν η (fun t (_ : X) ↦ c t) t = ν := fun t ↦
    tilted_const ν _
  simp [h]

/-! ### Dimension one -/

-- In dimension one the tuned regret is at most `1 + √(n log (n L) / 2)`.
example (f : ℕ → (Fin 1 → unitInterval) → ℝ) (hf01 : ∀ t x, 0 ≤ f t x ∧ f t x ≤ 1) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ t x y, |f t x - f t y| ≤ L * dist x y) (n : ℕ) (hnL : 1 < n * L)
    (x : Fin 1 → unitInterval) :
    ∑ t ∈ range n, f t x - ∑ t ∈ range n,
        ∫ y, f t y ∂(expWeights volume (√(8 * Real.log (n * L) / n)) f t) ≤
      1 + √(n * Real.log (n * L) / 2) := by
  have h := (expWeights_regret_le_lipschitz f hf01 hL0 hL n).2 x
  rw [Real.posLog_eq_log (hnL.le.trans (le_abs_self _))] at h
  simpa using h

/-! ### Boundary cases of the tuned bound -/

-- For `n L ≤ 1` the tuned learning rate is `0`, every law `p_t` is the Lebesgue law, and the regret
-- is at most `1`.
example {d : ℕ} (f : ℕ → (Fin d → unitInterval) → ℝ) (hf01 : ∀ t x, 0 ≤ f t x ∧ f t x ≤ 1)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ t x y, |f t x - f t y| ≤ L * dist x y) (n : ℕ)
    (hnL : n * L ≤ 1) (x : Fin d → unitInterval) :
    ∑ t ∈ range n, f t x - ∑ t ∈ range n, ∫ y, f t y ∂(expWeights volume 0 f t) ≤ 1 := by
  have h := (expWeights_regret_le_lipschitz f hf01 hL0 hL n).2 x
  have h0 : Real.posLog (n * L) = 0 := (Real.posLog_eq_zero_iff _).2
    (by rwa [abs_of_nonneg (by positivity)])
  simpa [h0] using h

-- With `d = 0` the cube is a point, the tuned learning rate is `0`, and the bound is `1`.
example (f : ℕ → (Fin 0 → unitInterval) → ℝ) (hf01 : ∀ t x, 0 ≤ f t x ∧ f t x ≤ 1)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ t x y, |f t x - f t y| ≤ L * dist x y) (n : ℕ)
    (x : Fin 0 → unitInterval) :
    ∑ t ∈ range n, f t x - ∑ t ∈ range n, ∫ y, f t y ∂(expWeights volume 0 f t) ≤ 1 := by
  simpa using (expWeights_regret_le_lipschitz f hf01 hL0 hL n).2 x

end Cslib.MachineLearning.ContinuousExponentialWeights
