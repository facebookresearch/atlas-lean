/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NoWaitFlowShopSchedulingDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : NoWaitFlowShopSchedulingInstance) :
    noWaitFlowShopSchedulingDec (bitEncode i) = true ↔
      WellFormed i ∧ NoWaitFlowShopSchedulingFeasible i := by
  simp [noWaitFlowShopSchedulingDec, bitDecode_bitEncode]

/-- Two half-open intervals are disjoint when one ends before the other starts. -/
private theorem ico_disjoint {a b c d : ℕ} (h : b ≤ c ∨ d ≤ a) :
    Disjoint (Set.Ico a b) (Set.Ico c d) := by
  refine Set.disjoint_left.2 fun x hx hy => ?_
  simp only [Set.mem_Ico] at hx hy
  omega

/-- The length of job `j`'s task on processor `p` is the `p`-th entry of its list, `0` when the
list is short. -/
example : taskLength ((2, [[3]], 1) : NoWaitFlowShopSchedulingInstance) 0 0 = 3 ∧
    taskLength ((2, [[3]], 1) : NoWaitFlowShopSchedulingInstance) 1 0 = 0 := by
  decide

/-- One job whose two unit tasks run at `0` and `1`, back to back, meets the deadline `2`. -/
private theorem one_feasible : NoWaitFlowShopSchedulingFeasible (2, [[1, 1]], 2) := by
  refine ⟨![![0], ![1]], ⟨⟨by decide, by unfold taskLength; decide, fun j p q hpq => ?_,
    by unfold taskLength; decide⟩, by unfold taskLength; decide⟩, by unfold taskLength; decide⟩
  apply ico_disjoint
  fin_cases j; fin_cases p <;> fin_cases q <;> simp_all [taskLength]

/-- The decision problem accepts the job with deadline `2`. -/
example : noWaitFlowShopSchedulingDec (bitEncode ((2, [[1, 1]], 2) :
    NoWaitFlowShopSchedulingInstance)) = true := by
  have hw : WellFormed ((2, [[1, 1]], 2) : NoWaitFlowShopSchedulingInstance) := by
    unfold WellFormed; decide
  simp [noWaitFlowShopSchedulingDec, bitDecode_bitEncode, hw, one_feasible]

/-- With deadline `1` the second task cannot start before `1` and ends after the deadline: the
well-formed instance is rejected. -/
example : WellFormed ((2, [[1, 1]], 1) : NoWaitFlowShopSchedulingInstance) ∧
    noWaitFlowShopSchedulingDec (bitEncode ((2, [[1, 1]], 1) :
      NoWaitFlowShopSchedulingInstance)) = false := by
  have hf : ¬ NoWaitFlowShopSchedulingFeasible (2, [[1, 1]], 1) := by
    rintro ⟨σ, ⟨⟨-, -, -, hD⟩, hflow⟩, -⟩
    have h := hflow 0 0 1 rfl
    have e := hD 1 0
    simp [taskLength] at h e
    omega
  exact ⟨by unfold WellFormed; decide, by simp [noWaitFlowShopSchedulingDec,
    bitDecode_bitEncode, hf]⟩

/-- Waiting between the two tasks gives a flow-shop schedule that meets the deadline `3`, but
not a no-wait one. -/
example : IsFlowShopSchedule (2, [[1, 1]], 3) ![![0], ![2]] ∧
    ¬ ∀ j (p q : Fin 2), q.1 = p.1 + 1 → ![![0], ![2]] q j =
      ![![0], ![2]] p j + taskLength (2, [[1, 1]], 3) p j := by
  refine ⟨⟨⟨by decide, by unfold taskLength; decide, fun j p q hpq => ?_,
    by unfold taskLength; decide⟩, by unfold taskLength; decide⟩, by unfold taskLength; decide⟩
  apply ico_disjoint
  fin_cases j; fin_cases p <;> fin_cases q <;> simp_all [taskLength]

/-- A job listing one task on two processors is malformed; its missing task reads as length
`0`, so it meets the deadline `1`. -/
example : NoWaitFlowShopSchedulingFeasible (2, [[1]], 1) ∧
    ¬ WellFormed ((2, [[1]], 1) : NoWaitFlowShopSchedulingInstance) := by
  refine ⟨⟨![![0], ![1]], ⟨⟨by decide, by unfold taskLength; decide, fun j p q hpq => ?_,
    by unfold taskLength; decide⟩, by unfold taskLength; decide⟩, by unfold taskLength; decide⟩,
    by unfold WellFormed; decide⟩
  apply ico_disjoint
  fin_cases j; fin_cases p <;> fin_cases q <;> simp_all [taskLength]

/-- No processors or a zero deadline is malformed. -/
example : ¬ WellFormed ((0, [], 1) : NoWaitFlowShopSchedulingInstance) ∧
    ¬ WellFormed ((1, [[1]], 0) : NoWaitFlowShopSchedulingInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : noWaitFlowShopSchedulingDec [true] = false := by
  have h : bitDecode (α := NoWaitFlowShopSchedulingInstance) [true] = none := rfl
  simp [noWaitFlowShopSchedulingDec, h]

end MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling
