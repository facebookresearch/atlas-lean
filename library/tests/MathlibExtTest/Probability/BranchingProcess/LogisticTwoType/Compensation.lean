/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Compensation

/-!
# Tests for compensation of the stopped jump–hold chain

A deterministic input checks the exit jump and exhaustion of the step budget separately.
A zero rate measure tests the compensated identity with two observations.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

private noncomputable def forward (x : ℕ) := Measure.dirac (x + 1)

private noncomputable def steps : Sample ℕ := (0, fun _ => (Nat.succ, 2))

example : stoppedState forward 2 {0} 3 1 steps = 1 := by
  have h : jumpState 1 steps ∉ ({0} : Set ℕ) := by decide
  unfold stoppedState
  rw [stoppedIndex_of_exit h (by decide : 1 ≤ 3)]
  norm_num [stoppedIndex, inside, arrival_succ, arrival_zero, jumpState, ctmcJumpChain,
    holdRate, forward, steps]

example : stoppedState forward 2 Set.univ 1 3 steps = 1 ∧
    activeValue forward 2 Set.univ 1 (fun _ => 7) 3 steps = 0 := by
  norm_num [activeValue, stoppedState, stoppedIndex, inside, arrival_succ, arrival_zero,
    jumpState, ctmcJumpChain, holdRate, forward, steps]

example (ν : Measure ℕ) [IsProbabilityMeasure ν] (J : ℕ) (f : ℕ → ℝ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (G : (Bool → ℕ) → ℝ) (hG : ∀ z, ‖G z‖ ≤ 2) :
    (∫ ω, observation 0 2 {0, 1} J (fun i : Bool => if i then 1 else 0) G ω *
      (f (stoppedState 0 2 {0, 1} J 3 ω) - f (stoppedState 0 2 {0, 1} J 1 ω)) ∂law 0 ν) = 0 := by
  rw [stopped_compensation (fun _ => by simp; infer_instance) (by norm_num)
    (by simp) ν J hf hG (by norm_num) (by norm_num) (by intro i; split <;> norm_num)]
  simp [activeValue, jumpGenerator]

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
