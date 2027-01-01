/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Paths

/-!
# Tests for jump and continuous paths

The right endpoint of a holding interval takes the new state. The path at zero acceleration
requires no hypothesis on the growth of the jump times.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

private noncomputable def sample : Sample ℕ := (7, fun _ => (Nat.succ, 2))

example : path (fun _ : ℕ => 0) sample (2 * 1) = 8 := by
  apply path_eq_jumpState (κ := fun _ : ℕ => 0) (K := 2) (t := 1) (k := 1)
    (ω := sample) (by norm_num) (fun _ => by norm_num [sample])
  · norm_num [arrival_succ, arrival_zero, holdRate, sample]
  · norm_num [arrival_succ, arrival_zero, holdRate, sample]

example (κ : ℕ × ℕ → Measure (ℕ × ℕ)) (ν : Measure (ℕ × ℕ)) [IsProbabilityMeasure ν] :
    AEMeasurable (frequencyPath κ 0 1) (law κ ν) :=
  aemeasurable_frequencyPath zero_le_one ν (fun h => (lt_irrefl _ h).elim)

example : Measurable (restrictPath 1 (fun _ (ω : ℝ) => ω)) :=
  measurable_restrictPath (fun _ => measurable_id) (fun _ => continuous_const) _

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
