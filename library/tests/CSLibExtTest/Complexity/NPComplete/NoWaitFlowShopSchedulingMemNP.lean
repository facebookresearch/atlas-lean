/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.NoWaitFlowShopSchedulingMemNP
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic.FinCases

/-!
# NO-WAIT FLOW-SHOP SCHEDULING NP membership tests

The tests decide an instance with two jobs on two processors and two instances with tasks of length
`0` on one processor and deadline `1`, accepted with two tasks and rejected with three, since the
start times on a processor are pairwise different.

The instance with two jobs and its schedule are `twoJobs 4` and `goodSched` of
`CSLibExtTest/Complexity/NPComplete/FlowShopScheduling.lean`, with the schedule transposed. The
feasibility proofs follow `one_feasible` of
`CSLibExtTest/Complexity/NPComplete/NoWaitFlowShopSchedulingDefs.lean`, and the rejection proof its
example with deadline `1`.
-/

namespace CSLibExtTest.Complexity.NPComplete.NoWaitFlowShopSchedulingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling

-- Jobs `(1, 2)` and `(2, 1)` on two processors: job `0` runs on `[0, 1)` and `[1, 3)`, job `1` on
-- `[1, 3)` and `[3, 4)`, which meets the deadline `4`.
private abbrev twoJobs : NoWaitFlowShopSchedulingInstance := (2, [[1, 2], [2, 1]], 4)

private theorem twoJobs_accepted : noWaitFlowShopSchedulingDec (bitEncode twoJobs) = true := by
  have hf : NoWaitFlowShopSchedulingFeasible twoJobs := by
    refine ⟨![![0, 1], ![1, 3]], ⟨⟨?inj, ?sep, ?disj, ?deadline⟩, ?flow⟩, ?noWait⟩
    case disj =>
      intro j p q hpq
      rw [Set.Ico_disjoint_Ico]
      fin_cases j <;> fin_cases p <;> fin_cases q <;> simp_all [taskLength, twoJobs]
    all_goals simp only [taskLength, twoJobs]; decide
  have hw : WellFormed twoJobs := by unfold WellFormed twoJobs; decide
  simp [noWaitFlowShopSchedulingDec, bitDecode_bitEncode, hw, hf]

-- Two tasks of length `0` on one processor start at `0` and `1`, by the deadline `1`.
example : noWaitFlowShopSchedulingDec
    (bitEncode ((1, [[0], [0]], 1) : NoWaitFlowShopSchedulingInstance)) = true := by
  have hw : WellFormed ((1, [[0], [0]], 1) : NoWaitFlowShopSchedulingInstance) := by
    unfold WellFormed; decide
  have hf : NoWaitFlowShopSchedulingFeasible (1, [[0], [0]], 1) := by
    refine ⟨![![0, 1]], ⟨⟨?inj, ?sep, ?disj, ?deadline⟩, ?flow⟩, ?noWait⟩
    case disj => exact fun j p q hpq => absurd (Subsingleton.elim p q) hpq
    all_goals simp only [taskLength]; decide
  simp [noWaitFlowShopSchedulingDec, bitDecode_bitEncode, hw, hf]

-- Three tasks of length `0` on one processor would need three different start times in
-- `{0, 1}`.
private abbrev threeZero : NoWaitFlowShopSchedulingInstance := (1, [[0], [0], [0]], 1)

private theorem threeZero_rejected :
    noWaitFlowShopSchedulingDec (bitEncode threeZero) = false := by
  have hf : ¬ NoWaitFlowShopSchedulingFeasible threeZero := by
    rintro ⟨σ, ⟨⟨hinj, -, -, hD⟩, -⟩, -⟩
    have h₀ := hD 0 0
    have h₁ := hD 0 1
    have h₂ := hD 0 2
    have h₀₁ : σ 0 0 ≠ σ 0 1 := fun h => absurd (hinj 0 h) (by decide)
    have h₀₂ : σ 0 0 ≠ σ 0 2 := fun h => absurd (hinj 0 h) (by decide)
    have h₁₂ : σ 0 1 ≠ σ 0 2 := fun h => absurd (hinj 0 h) (by decide)
    simp only [taskLength, threeZero] at h₀ h₁ h₂
    simp at h₀ h₁ h₂
    omega
  simp [noWaitFlowShopSchedulingDec, bitDecode_bitEncode, hf]

end CSLibExtTest.Complexity.NPComplete.NoWaitFlowShopSchedulingMemNP
