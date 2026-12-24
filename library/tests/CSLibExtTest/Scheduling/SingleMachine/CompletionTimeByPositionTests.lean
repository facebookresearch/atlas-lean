/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.SingleMachine.CompletionTimeByPosition
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Total completion time by position checks

Concrete consumers of `CSLibExt.Scheduling.SingleMachine.CompletionTimeByPosition`: three jobs
with processing times `2, 3, 5` run in the order `2, 0, 1`, whose completion times `5, 7, 10`
sum to `22 = 3 * 5 + 2 * 2 + 1 * 3`, also as the total weighted completion time with unit
weights; two jobs over `ℤ` with a negative processing time; and the empty job type. Elaboration
checks, not results.
-/

namespace CSLibExtTest.Scheduling.SingleMachine.CompletionTimeByPosition

open Cslib.Scheduling.SingleMachine

/-! ### Three jobs -/

/-- Processing times `2, 3, 5` of three jobs. -/
def p : Fin 3 → ℕ := ![2, 3, 5]

/-- The jobs run in the order `2, 0, 1`. -/
def σ : List (Fin 3) := [2, 0, 1]

theorem isSchedule_σ : IsSchedule σ := ⟨by decide, by decide⟩

-- Jobs `2, 0, 1` finish at `5`, `5 + 2` and `5 + 2 + 3`.
example : ∑ j, completionTime p σ j = 22 := by
  simp [Fin.sum_univ_three, completionTime, p, σ]

-- The position-weighted form: `3 * 5 + 2 * 2 + 1 * 3 = 22`.
example : ∑ j, completionTime p σ j = 3 * 5 + 2 * 2 + 1 * 3 := by
  rw [(sum_completionTime_eq_sum_length_sub_mul p isSchedule_σ).2]
  decide

-- The same sum is the total weighted completion time with unit weights.
example : totalWeightedCompletionTime p (fun _ => 1) σ = 22 := by
  rw [(sum_completionTime_eq_sum_length_sub_mul p isSchedule_σ).1]
  simp [Fin.sum_univ_three, completionTime, p, σ]

/-! ### A negative processing time -/

/-- Processing times `-1, 4` of two jobs, in `ℤ`. -/
def q : Fin 2 → ℤ := ![-1, 4]

-- Jobs `1, 0` finish at `4` and `4 - 1`, and `4 + 3 = 2 * 4 + 1 * (-1)`.
example : ∑ j, completionTime q [1, 0] j = 2 * 4 + 1 * (-1) := by
  rw [(sum_completionTime_eq_sum_length_sub_mul q (σ := [1, 0]) ⟨by decide, by decide⟩).2]
  simp [Fin.sum_univ_two, q]

/-! ### No jobs -/

-- The empty list is the only schedule of no jobs, and both sides are `0`.
example (r : Empty → ℕ) : ∑ j, completionTime r [] j = 0 := by
  rw [(sum_completionTime_eq_sum_length_sub_mul r (σ := []) ⟨List.nodup_nil, fun j => j.elim⟩).2]
  simp

end CSLibExtTest.Scheduling.SingleMachine.CompletionTimeByPosition
