/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.OptimalTransport.WassersteinContraction
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Tactic

/-!
# Tests for Wasserstein contractions on a compact metric space

The results of `MathlibExt.MeasureTheory.OptimalTransport.WassersteinContraction` on the compact
metric space `[0, 1]`: a constant map is a contraction with factor `0` whose fixed point is its
value, a constant kernel contracts `W_1` by the factor `0`, and the integral against a measure
composed with a constant kernel is the integral against the kernel's measure.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal NNReal
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace MathlibExtTest.MeasureTheory.OptimalTransport.WassersteinContraction

/-- The Dirac mass at `0` on `[0, 1]`. -/
def dirac0 : ProbabilityMeasure I := ⟨Measure.dirac 0, inferInstance⟩

/-- `exists_fixedPoint_of_wasserstein_contraction` applies to the constant map with value `δ_0`,
a contraction with factor `0`: its fixed point is `δ_0`, reached after one step. -/
example : ∃ μ₀ : ProbabilityMeasure I, μ₀ = dirac0 ∧
    ∀ μ (n : ℕ), wasserstein 1 ((fun _ : ProbabilityMeasure I => dirac0)^[n] μ) μ₀ ≤
      ((0 : ℝ≥0) : ℝ≥0∞) ^ n * wasserstein 1 μ μ₀ := by
  obtain ⟨μ₀, hfix, -, hrate⟩ := exists_fixedPoint_of_wasserstein_contraction (X := I) le_rfl
    (T := fun _ => dirac0) zero_lt_one
    (fun μ ν => by simp only [wasserstein_self one_pos]; exact zero_le)
  exact ⟨μ₀, hfix.symm, hrate⟩

/-- `wasserstein_lt_top_of_compactSpace`: `W_1` is finite on `[0, 1]`. -/
example (μ ν : ProbabilityMeasure I) : wasserstein 1 μ ν < ⊤ :=
  wasserstein_lt_top_of_compactSpace le_rfl μ ν

/-- `wasserstein_one_le_of_forall_lipschitz` gives `W_1(μ, μ) ≤ 0`. -/
example (μ : ProbabilityMeasure I) : wasserstein 1 μ μ ≤ ENNReal.ofReal 0 :=
  wasserstein_one_le_of_forall_lipschitz fun _ _ => by simp

/-- `wasserstein_one_bind_le` applies to a constant kernel, which maps every function to a
constant, so contracts `W_1` by the factor `0`. -/
example (μ μ' ν : ProbabilityMeasure I) :
    wasserstein 1 (μ.bind (Kernel.const I (ν : Measure I)))
      (μ'.bind (Kernel.const I (ν : Measure I))) ≤ ((0 : ℝ≥0) : ℝ≥0∞) * wasserstein 1 μ μ' :=
  wasserstein_one_bind_le (fun ψ _ => by
    simpa only [Kernel.const_apply] using LipschitzWith.const (∫ y, ψ y ∂(ν : Measure I))) μ μ'

/-- `MeasureTheory.Measure.integral_bind` for a constant kernel: the integral of the identity
of `[0, 1]` against `μ` composed with the constant kernel at `ν` is its integral against `ν`. -/
example (μ ν : ProbabilityMeasure I) :
    ∫ y, (y : ℝ) ∂((μ : Measure I).bind (Kernel.const I (ν : Measure I))) =
      ∫ y, (y : ℝ) ∂(ν : Measure I) := by
  have : IsProbabilityMeasure ((μ : Measure I).bind (Kernel.const I (ν : Measure I))) :=
    inferInstance
  have hint : Integrable (fun y : I => (y : ℝ))
      ((μ : Measure I).bind (Kernel.const I (ν : Measure I))) :=
    (BoundedContinuousFunction.mkOfCompact ⟨fun y : I => (y : ℝ), continuous_subtype_val⟩).integrable
      _
  rw [Measure.integral_bind _ _ hint]
  simp

end MathlibExtTest.MeasureTheory.OptimalTransport.WassersteinContraction
