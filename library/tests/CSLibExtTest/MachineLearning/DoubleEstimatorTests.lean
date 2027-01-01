/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.DoubleEstimator

/-!
# Tests for maximization bias and the double estimator

* With the least-index maximizing rule and two families with the same means, the single estimator
  `E[max_a X a]` is at least the largest mean, and the double estimator `E[Y a*]` at most.
* With two actions, the double estimator is `P(a* = false) E[Y false] + P(a* = true) E[Y true]`,
  and it is at least the smallest mean.
-/

namespace CSLibExtTest.MachineLearning.DoubleEstimator

open Cslib.MachineLearning.DoubleEstimator MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

example {X Y : Bool → Ω → ℝ} (hX : ∀ a, Integrable (X a) μ) (hXm : ∀ a, Measurable (X a))
    (hY : ∀ a, Integrable (Y a) μ) (hmean : ∀ a, ∫ ω, X a ω ∂μ = ∫ ω, Y a ω ∂μ)
    (hind : IndepFun (fun ω a ↦ X a ω) (fun ω a ↦ Y a ω) μ) :
    ∃ f : (Bool → ℝ) → Bool, (∀ (x : Bool → ℝ) b, x b ≤ x (f x)) ∧
      ∫ ω, Y (f fun a ↦ X a ω) ω ∂μ ≤ ⨆ a, ∫ ω, Y a ω ∂μ ∧
      ⨆ a, ∫ ω, Y a ω ∂μ ≤ ∫ ω, ⨆ a, X a ω ∂μ := by
  obtain ⟨f, hfmax, hf⟩ := exists_argmax_rule (K := Bool)
  refine ⟨f, hfmax, (integral_select_eq_sum f hf hXm hY hind).2.2, ?_⟩
  have h := iSup_integral_le_integral_iSup (μ := μ) hX
  simp only [hmean] at h
  exact h

example {X Y : Bool → Ω → ℝ} (f : (Bool → ℝ) → Bool) (hf : ∀ a, MeasurableSet {x | f x = a})
    (hXm : ∀ a, Measurable (X a)) (hY : ∀ a, Integrable (Y a) μ)
    (hind : IndepFun (fun ω a ↦ X a ω) (fun ω a ↦ Y a ω) μ) :
    ∫ ω, Y (f fun a ↦ X a ω) ω ∂μ =
      μ.real {ω | f (fun b ↦ X b ω) = false} * ∫ ω, Y false ω ∂μ +
        μ.real {ω | f (fun b ↦ X b ω) = true} * ∫ ω, Y true ω ∂μ := by
  rw [(integral_select_eq_sum f hf hXm hY hind).1, Fintype.sum_bool, add_comm]

example {X Y : Bool → Ω → ℝ} (f : (Bool → ℝ) → Bool) (hf : ∀ a, MeasurableSet {x | f x = a})
    (hXm : ∀ a, Measurable (X a)) (hY : ∀ a, Integrable (Y a) μ)
    (hind : IndepFun (fun ω a ↦ X a ω) (fun ω a ↦ Y a ω) μ) :
    ⨅ a, ∫ ω, Y a ω ∂μ ≤ ∫ ω, Y (f fun a ↦ X a ω) ω ∂μ :=
  (integral_select_eq_sum f hf hXm hY hind).2.1

end CSLibExtTest.MachineLearning.DoubleEstimator
