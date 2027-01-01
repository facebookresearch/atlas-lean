/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.PrivateStability

/-!
# Tests for the stability of differentially private learners

* For pure $\varepsilon$-differential privacy ($\delta = 0$) the stability parameter is
  $e^\varepsilon - 1$.
* A learner whose output law does not depend on the sample is $(0, 0)$-differentially private, and
  its averaged loss is $0$-uniformly stable.

The examples assume probability laws of the outputs and a loss with values in $[0, 1]$, measurable
in the output; the first also assumes $\varepsilon \ge 0$ and $\varepsilon$-differential privacy.
-/

namespace CSLibExtTest.MachineLearning.GeneralizationBounds.PrivateStability

open MeasureTheory CSLibExt.MachineLearning.GeneralizationBounds
open Cslib.Crypto.Privacy (DifferentiallyPrivate hammingAdj)

/-- For pure $\varepsilon$-differentially private learners with probability laws as outputs,
$\varepsilon \ge 0$ and a $[0, 1]$-valued loss measurable in the output, the averaged loss is
$(e^\varepsilon - 1)$-uniformly stable. -/
example {𝒵 Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {M : (Fin n → 𝒵) → Measure Ω}
    [∀ S, IsProbabilityMeasure (M S)] {ℓ : Ω → 𝒵 → ℝ} (hℓ : ∀ z, Measurable fun ω ↦ ℓ ω z)
    (hℓ01 : ∀ ω z, ℓ ω z ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate hammingAdj M ε 0) :
    IsUniformlyStable (fun μ z ↦ ∫ ω, ℓ ω z ∂μ) M (Real.exp ε - 1) := by
  have h := isUniformlyStable_of_differentiallyPrivate hℓ hℓ01 hε le_rfl
    (by simpa using hM)
  simpa using h

/-- For a fixed probability law of the outputs and a $[0, 1]$-valued loss measurable in the
output, the learner that ignores its sample has $0$-uniformly stable averaged loss. -/
example {𝒵 Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ℓ : Ω → 𝒵 → ℝ} (hℓ : ∀ z, Measurable fun ω ↦ ℓ ω z)
    (hℓ01 : ∀ ω z, ℓ ω z ∈ Set.Icc (0 : ℝ) 1) :
    IsUniformlyStable (fun ν z ↦ ∫ ω, ℓ ω z ∂ν) (fun _ : Fin n → 𝒵 ↦ μ) 0 := by
  have hM : DifferentiallyPrivate hammingAdj (fun _ : Fin n → 𝒵 ↦ μ) 0 (ENNReal.ofReal 0) :=
    fun _ _ _ S _ ↦ by simp
  have h := isUniformlyStable_of_differentiallyPrivate hℓ hℓ01 le_rfl le_rfl hM
  simpa using h

end CSLibExtTest.MachineLearning.GeneralizationBounds.PrivateStability
