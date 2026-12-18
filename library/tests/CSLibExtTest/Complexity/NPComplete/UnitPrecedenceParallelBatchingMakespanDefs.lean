/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingMakespanDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingMakespan

open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
  (PrecedenceConstrainedSchedulingInstance PrecedenceConstrainedSchedulingFeasible Prec running
    taskLength)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two unit jobs, batch capacity `b`, the pairs `ps`, and the makespan bound `D`. -/
private abbrev twoJobs (b : ℕ) (ps : List (ℕ × ℕ)) (D : ℕ) :
    PrecedenceConstrainedSchedulingInstance :=
  ([1, 1], b, ps, D)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : PrecedenceConstrainedSchedulingInstance) :
    unitPrecedenceParallelBatchingMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i := by
  simp [unitPrecedenceParallelBatchingMakespanDec, bitDecode_bitEncode]

/-- The chain `0 → 1` with capacity `1` is well formed. -/
private theorem chain_wellFormed (D : ℕ) (hD : D = 2 ∨ D = 1) :
    WellFormed (twoJobs 1 [(0, 1)] D) := by
  rcases hD with rfl | rfl <;>
  · refine ⟨⟨by decide, by decide, by decide, { irrefl := ?_, trans := ?_ }, by decide⟩,
      by decide⟩
    · unfold Prec; decide
    · unfold Prec; decide

/-- One job per batch, job `t` at time `t`: makespan `2`. -/
private theorem chain_two_feasible :
    PrecedenceConstrainedSchedulingFeasible (twoJobs 1 [(0, 1)] 2) := by
  refine ⟨fun t => t.1, fun u => ?_, by decide, by unfold Prec; decide⟩
  by_cases hu : u < 2
  · interval_cases u <;> decide
  · unfold running
    rw [Finset.filter_false_of_mem fun t _ => by
      have ht : t.1 < 2 := t.2
      have hl : taskLength (twoJobs 1 [(0, 1)] 2) t = 1 := by fin_cases t <;> rfl
      rw [hl]; dsimp only; omega]
    simp

/-- The chain needs two time units, beyond the bound `1`. -/
private theorem chain_one_infeasible :
    ¬ PrecedenceConstrainedSchedulingFeasible (twoJobs 1 [(0, 1)] 1) := by
  rintro ⟨σ, -, hD, hprec⟩
  have h := hprec 0 1 (by unfold Prec; decide)
  have d := hD 1
  change σ 0 + 1 ≤ σ 1 at h
  change σ 1 + 1 ≤ 1 at d
  omega

/-- The decision problem accepts the encoding of the chain with bound `2`. -/
example :
    unitPrecedenceParallelBatchingMakespanDec (bitEncode (twoJobs 1 [(0, 1)] 2)) = true := by
  simp [unitPrecedenceParallelBatchingMakespanDec, bitDecode_bitEncode,
    chain_wellFormed 2 (.inl rfl), chain_two_feasible]

/-- It rejects the encoding of the well-formed chain with bound `1`. -/
example : WellFormed (twoJobs 1 [(0, 1)] 1) ∧
    unitPrecedenceParallelBatchingMakespanDec (bitEncode (twoJobs 1 [(0, 1)] 1)) = false :=
  ⟨chain_wellFormed 1 (.inr rfl), by
    simp [unitPrecedenceParallelBatchingMakespanDec, bitDecode_bitEncode, chain_one_infeasible]⟩

/-- Malformed but feasible: capacity `2` is not below the two jobs; the parent model accepts the
instance and both jobs share one batch, yet the decision problem rejects it through `b < n`. -/
example : PrecedenceConstrainedScheduling.WellFormed (twoJobs 2 [] 1) ∧
    PrecedenceConstrainedSchedulingFeasible (twoJobs 2 [] 1) ∧
    unitPrecedenceParallelBatchingMakespanDec (bitEncode (twoJobs 2 [] 1)) = false := by
  have hw : ¬ WellFormed (twoJobs 2 [] 1) := fun h => absurd h.2 (by decide)
  refine ⟨⟨by decide, by decide, by decide, { irrefl := ?_, trans := ?_ }, by decide⟩,
    ⟨fun _ => 0, fun u => (Finset.card_le_univ _).trans (by decide), by decide,
      by unfold Prec; decide⟩, ?_⟩
  · unfold Prec; decide
  · unfold Prec; decide
  · simp [unitPrecedenceParallelBatchingMakespanDec, bitDecode_bitEncode, hw]

/-- Malformed: a job of length `2`, or the pair `(0, 0)`. -/
example : ¬ WellFormed (([2, 1], 1, [], 3) : PrecedenceConstrainedSchedulingInstance) ∧
    ¬ WellFormed (twoJobs 1 [(0, 0)] 3) :=
  ⟨fun h => absurd (h.1.1 2 (by decide)) (by decide),
    fun h => h.1.2.2.2.1.irrefl 0 (by unfold Prec; decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitPrecedenceParallelBatchingMakespanDec [true] = false := by
  have h : bitDecode (α := PrecedenceConstrainedSchedulingInstance) [true] = none := rfl
  simp [unitPrecedenceParallelBatchingMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingMakespan
