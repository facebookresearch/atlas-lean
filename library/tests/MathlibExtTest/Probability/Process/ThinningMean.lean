/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.ThinningMean
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.NormNum

/-! # Tests for the expected number of points of a thinning

* Keeping each of `3` points with probability `1 / 2`, by independent fair coins, keeps `3 / 2`
  points on average.
* Marks that are always `true` keep every point, so the thinning has the expectation of the
  process.
-/

set_option autoImplicit false

namespace MathlibExtTest.Probability.Process.ThinningMean

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- Fair coins, as coordinates of a product space. -/
def coin (i : ℕ) (ω : ℕ → Bool) : Bool := ω i

/-- Keeping each of `3` points independently with probability `1 / 2` keeps `3 / 2` points on
average. -/
example (t : ℝ≥0) :
    ∫⁻ ω, (PoissonProcess.thinning (fun _ _ ↦ 3) coin t ω : ℝ≥0∞)
      ∂Measure.infinitePi (fun _ : ℕ ↦ (uniformOn univ : Measure Bool)) = 2⁻¹ * 3 := by
  set P := Measure.infinitePi fun _ : ℕ ↦ (uniformOn univ : Measure Bool)
  have hcoin (i : ℕ) : P {ω | coin i ω = true} = 2⁻¹ := by
    have hlaw : HasLaw (coin i) (uniformOn univ) P :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (uniformOn univ : Measure Bool)) i).hasLaw
    rw [hlaw.measure_eq (p := fun b ↦ b = true) (measurableSet_singleton true), uniformOn_univ]
    simp
  rw [PoissonProcess.lintegral_thinning (N := fun _ _ ↦ 3) (B := coin) aemeasurable_const
    (fun i ↦ (measurable_pi_apply i).aemeasurable) hcoin fun i ↦ indepFun_const_left _ _]
  simp

/-- Marks that are always `true` keep every point. -/
example {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) (ω : Ω) :
    PoissonProcess.thinning N (fun _ _ ↦ true) t ω = N t ω := by
  simp [PoissonProcess.thinning]

/-- With marks that are always `true`, the thinning has the expected number of points of the
process. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} {t : ℝ≥0} (hN : AEMeasurable (N t) P) :
    ∫⁻ ω, (PoissonProcess.thinning N (fun _ _ ↦ true) t ω : ℝ≥0∞) ∂P =
      ∫⁻ ω, (N t ω : ℝ≥0∞) ∂P := by
  rw [PoissonProcess.lintegral_thinning (B := fun _ _ ↦ true) (p := 1) hN
    (fun _ ↦ aemeasurable_const) (fun _ ↦ by simp) fun _ ↦ indepFun_const_right _ _, one_mul]

end MathlibExtTest.Probability.Process.ThinningMean
