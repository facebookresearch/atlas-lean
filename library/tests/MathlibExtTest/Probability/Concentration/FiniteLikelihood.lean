/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Concentration.FiniteLikelihood

/-! # Tests for simultaneous likelihood concentration

Sources: Hoeffding (1963), doi:10.1080/01621459.1963.10500830, Theorem 2. -/

open MeasureTheory ProbabilityTheory

-- An empty candidate class has zero failure probability, without a nonemptiness premise.
example (μ : Fin 2 → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi μ).real {x : Fin 2 → Bool | ∃ j ∈ (∅ : Finset Bool), x 0 = j} = 0 := by simp

-- Different true coordinate laws are allowed. For a singleton candidate the prefactor is two.
example (μ : Fin 2 → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
    (f : Fin 2 → Bool → ℝ) (hf : ∀ i, Measurable (f i)) (hb : ∀ i x, |Real.log (f i x)| ≤ 1) :
    (Measure.pi μ).real {x | (1 : ℝ) ≤ |(1 / 2) * ∑ i, Real.log (f i (x i)) -
      (1 / 2) * ∑ i, ∫ y, Real.log (f i (y i)) ∂(Measure.pi μ)|} ≤
      2 * Real.exp (-1) := by
  have h := finite_likelihood_concentration ({()} : Finset Unit) μ f (fun _ _ _ => 1)
    (B := 1) (t := 1) zero_le_one (fun _ _ i => (hf i).log.sub measurable_const)
    (by intro _ _ i y; simpa using hb i y)
  norm_num at h ⊢
  exact h
