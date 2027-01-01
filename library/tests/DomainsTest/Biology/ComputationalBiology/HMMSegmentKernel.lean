/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.HMMSegmentKernel
import DomainsTest.Biology.ComputationalBiology.HMMSegmentDuration
import Mathlib.Tactic.NormNum

/-! # Counter durations, segment boundaries and modes -/

open Finset Domains.Biology.ComputationalBiology.HMMSegmentDuration

namespace DomainsTest.Biology.ComputationalBiology.HMMSegmentDuration

private theorem stochastic : IsStochastic twoState := by
  constructor
  · rintro (_ | _) (_ | _) <;> norm_num [twoState]
  · rintro (_ | _) <;> norm_num [twoState, Fintype.sum_bool]

-- The three entries refer to durations one through three, not zero through two.
example : ∃ p : Fin 3 → ℝ, durationTable p 0 = 0 ∧ durationTable p 3 = 1 / 4 ∧
    durationTable p 4 = 0 ∧ ∑' d, counterExit twoState (durationTable p) true d false = 1 / 4 := by
  obtain ⟨p, _, _, he, _, ht⟩ := finiteDuration_fixedGraph stochastic true
    wLadder_nonneg wLadder_supp wLadder_sum
  refine ⟨p, ?_⟩
  rw [ht false, he]
  norm_num [wLadder, twoState]

-- A segment can end with a transition back into the same state.
example : counterExit twoState wLadder true 1 true = 3 / 8 := by
  norm_num [counterExit, explicitDurationProb_eq, wLadder, twoState]

-- A two-state self-loop chain has a mode, but not at duration one.
example : ∃ m, 2 ≤ m ∧ ∀ d,
    entryDurationProb (selfLoopChain 2 (1 / 2)) (univ.erase none) none d ≤
    entryDurationProb (selfLoopChain 2 (1 / 2)) (univ.erase none) none m :=
  (selfLoopChain_mean_mode (p := 1 / 2) (by decide : 1 ≤ 2) (by norm_num) (by norm_num)).2.1

end DomainsTest.Biology.ComputationalBiology.HMMSegmentDuration
