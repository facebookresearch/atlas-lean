/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.CramerDistance

/-!
# Tests for the supremum Cramér metric

* **Boundary cases.** With one state and one action the supremum Cramér metric is the Cramér
  distance of the single components; with no states it is `0`.
* **A supremum, not a sum.** With two states it is the larger of the two component distances,
  not their sum.
* **Equal families.** The metric of a family with itself is `0`, whatever the component laws.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.CramerDistanceTest

open Cslib.Algorithms.Lean.MarkovDecision MathlibExt.Probability.CramerDistance MeasureTheory
open scoped ENNReal

example (η μ : ReturnDistribution Unit Unit) :
    ReturnDistribution.supCramerDistance η μ = cramerDistance (η () ()) (μ () ()) := by
  simp [ReturnDistribution.supCramerDistance]

example (η μ : ReturnDistribution Empty Unit) : ReturnDistribution.supCramerDistance η μ = 0 := by
  simp [ReturnDistribution.supCramerDistance]

-- Two states and one action: the larger component distance, not the sum of the two.
example (η μ : ReturnDistribution Bool Unit) :
    ReturnDistribution.supCramerDistance η μ =
      max (cramerDistance (η false ()) (μ false ())) (cramerDistance (η true ()) (μ true ())) := by
  simp [ReturnDistribution.supCramerDistance, iSup_bool_eq, max_comm]

-- Laws swapped between the two states give the same component distance twice; the supremum is
-- that distance, where a sum would double it.
example (ν₀ ν₁ : ProbabilityMeasure ℝ) :
    ReturnDistribution.supCramerDistance (S := Bool) (A := Unit)
      (fun x _ ↦ if x then ν₁ else ν₀) (fun x _ ↦ if x then ν₀ else ν₁) = cramerDistance ν₀ ν₁ := by
  simp [ReturnDistribution.supCramerDistance, iSup_bool_eq, cramerDistance_comm ν₁ ν₀]

example (η : ReturnDistribution ℕ Bool) : ReturnDistribution.supCramerDistance η η = 0 :=
  ReturnDistribution.supCramerDistance_self η

end Cslib.Algorithms.Lean.MarkovDecision.CramerDistanceTest
