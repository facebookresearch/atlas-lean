/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Clock

/-!
# Tests for the exit estimate and logistic generator

At the initial time, being outside the set already counts as an exit. A population consisting
of one type illustrates the quadratic death term. Zero offspring measures still allow
arbitrary nonnegative mutation rates in the nonexplosion result.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

example (κ : ℕ → Measure ℕ) (ω : Sample ℕ) (h : ω.1 = 2) : ω ∈ exitBy κ 1 {0, 1} 0 :=
  ⟨0, (arrival_zero κ 1 ω).le, by change ω.1 ∉ ({0, 1} : Set ℕ); simp [h]⟩

example (θp θm : ℝ≥0) :
    jumpGenerator (rateMeasure 0 0 3 θp θm 2) ((2 : ℕ) : ℝ)
      (fun x => if x.1 + x.2 = 2 then 1 else 0) (0, 2) = -12 := by
  have hb (n : ℕ) : ‖if n = 2 then (1 : ℝ) else 0‖ ≤ 1 := by split <;> simp
  rw [jumpGenerator_total 0 0 3 θp θm 2 (g := fun n => if n = 2 then 1 else 0) hb]
  norm_num

example (ν : Measure (ℕ × ℕ)) [IsProbabilityMeasure ν] (θp θm : ℝ≥0) :
    ∀ᵐ ω ∂law (rateMeasure 0 0 3 θp θm 2) ν,
      Tendsto (fun n => arrival (rateMeasure 0 0 3 θp θm 2) 2 n ω) atTop atTop := by
  simpa using ae_arrival_atTop_rateMeasure (μp := 0) (μm := 0) (m := 3) (K := 2)
    (by norm_num) (by decide) (by simp) (by simp) θp θm ν

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
