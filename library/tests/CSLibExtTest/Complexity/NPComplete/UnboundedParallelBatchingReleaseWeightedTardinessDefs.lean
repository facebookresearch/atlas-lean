/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardinessDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardiness

open BoundedParallelBatchingReleaseCompletion (IsBatchSequence completion)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : UnboundedParallelBatchingReleaseWeightedTardinessInstance) :
    unboundedParallelBatchingReleaseWeightedTardinessDec (bitEncode i) = true ↔
      WellFormed i ∧ UnboundedParallelBatchingReleaseWeightedTardinessFeasible i := by
  simp [unboundedParallelBatchingReleaseWeightedTardinessDec, bitDecode_bitEncode]

open UnboundedParallelBatchingReleaseWeightedTardiness (Job proc release dueDate weight)
open BoundedParallelBatchingReleaseCompletion (batchLength)

/-- Short name for the instance type. -/
private abbrev Inst : Type := UnboundedParallelBatchingReleaseWeightedTardinessInstance

/-- A job completes no earlier than its batch starts plus its own processing time: the batch
length is the largest processing time in the batch. -/
private theorem start_add_proc_le (i : Inst) (B : Job i → ℕ) (S : ℕ → ℕ) (j : Job i) :
    S (B j) + proc i j ≤ completion (proc i) B S j := by
  unfold completion batchLength
  have : proc i j ≤ (Finset.univ.filter fun j' => B j' = B j).sup (proc i) :=
    Finset.le_sup (f := proc i) (by simp)
  exact Nat.add_le_add_left this _

/-- A single batch is a batch sequence. -/
private theorem one_batch (i : Inst) (S : ℕ → ℕ) : IsBatchSequence (proc i) (fun _ => 0) S := by
  intro j j' h
  exact absurd h (lt_irrefl 0)

/-- Two unit jobs released at `0`, due at `1`, weight `1`, bound `0`. -/
private abbrev yes : Inst := ([(1, 0, 1, 1), (1, 0, 1, 1)], 0)

/-- Jobs of lengths `1` and `2` in one batch both complete at `2`, the longer length. -/
example : completion (proc ([(1, 0, 5, 1), (2, 0, 5, 1)], 0)) (fun _ => 0) (fun _ => 0) 0 = 2 := by
  decide

/-- One unit job released at `1`, due at `1`, weight `1`, bound `0`. -/
private abbrev no : Inst := ([(1, 1, 1, 1)], 0)

/-- Both jobs in one batch at time `0` complete at `1`, on time. -/
private theorem yes_feasible : UnboundedParallelBatchingReleaseWeightedTardinessFeasible yes :=
  ⟨fun _ => 0, fun _ => 0, one_batch _ _, by decide, by decide⟩

/-- The decision problem accepts `yes`. -/
example : unboundedParallelBatchingReleaseWeightedTardinessDec (bitEncode yes) = true := by
  have hw : WellFormed yes := by unfold WellFormed; decide
  simp [unboundedParallelBatchingReleaseWeightedTardinessDec, bitDecode_bitEncode, hw, yes_feasible]

/-- Released at `1`, the job completes at `2` or later, after its due date `1`: the weighted
tardiness is at least `1`. -/
private theorem no_infeasible : ¬ UnboundedParallelBatchingReleaseWeightedTardinessFeasible no := by
  rintro ⟨B, S, -, hr, hK⟩
  have hc := start_add_proc_le no B S 0
  have h1 : release no 0 = 1 := rfl
  have h2 := hr 0
  have e : proc no 0 = 1 ∧ dueDate no 0 = 1 ∧ weight no 0 = 1 := by decide
  change ∑ j : Fin 1, weight no j * (completion (proc no) B S j - dueDate no j) ≤ 0 at hK
  simp only [Fin.sum_univ_one, e.2.2, e.2.1, one_mul] at hK
  omega

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧
    unboundedParallelBatchingReleaseWeightedTardinessDec (bitEncode no) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [unboundedParallelBatchingReleaseWeightedTardinessDec, bitDecode_bitEncode, no_infeasible]

/-- A job of processing time `0` is malformed, although it completes at `0`, on time. -/
example : UnboundedParallelBatchingReleaseWeightedTardinessFeasible (([(0, 0, 0, 1)], 0) : Inst) ∧
    ¬ WellFormed (([(0, 0, 0, 1)], 0) : Inst) := by
  refine ⟨⟨fun _ => 0, fun _ => 0, one_batch _ _, by decide, by decide⟩, ?_⟩
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : unboundedParallelBatchingReleaseWeightedTardinessDec [true] = false := by
  have h : bitDecode (α := Inst) [true] = none := rfl
  simp [unboundedParallelBatchingReleaseWeightedTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardiness
