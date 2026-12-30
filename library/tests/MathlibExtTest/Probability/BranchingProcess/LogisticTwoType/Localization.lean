/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Localization

/-! Check the initial evaluation and compensation with one past observation. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

example (R : Regime) (K : ℕ) :
    R.localized (K + 1) 0 =ᵐ[R.inputs (K + 1)] fun ω => fraction ω.1 :=
  R.localized_zero (Nat.succ_pos K)

example (R : Regime) (K : ℕ) (hk : 0 < K) :
    (∫ ω, R.localized K 1 ω * (R.localized K 2 ω - R.localized K 1 ω) ∂R.inputs K) =
      ∫ u in Set.Ioc (1 : ℝ) 2, ∫ ω, R.localized K 1 ω * R.active K id u ω ∂R.inputs K :=
  R.localized_compensation (r := fun _ : Unit => 1) (G := fun z => z ()) (C := 1) hk
    continuous_id (fun z hz => by
      rw [Real.norm_of_nonneg (hz ()).1]
      exact (hz ()).2) (by norm_num) (by norm_num) (fun _ => le_rfl)

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
