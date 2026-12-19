/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletionDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : PrecedenceUnitWeightCompletionInstance) :
    precedenceUnitWeightCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ PrecedenceUnitWeightCompletionFeasible i := by
  simp [precedenceUnitWeightCompletionDec, bitDecode_bitEncode]

open PrecedenceWeightedCompletion (PrecedenceWeightedCompletionFeasible WeightedCompletion)

/-- The only orderings of two jobs. -/
private theorem perm_two (order : List ℕ) (h : order.Perm (List.range 2)) :
    order = [0, 1] ∨ order = [1, 0] := by
  have hl := h.length_eq
  simp only [List.length_range] at hl
  match order, hl with
  | [a, b], _ =>
    have ha : a ∈ List.range 2 := h.subset (by simp)
    have hb : b ∈ List.range 2 := h.subset (by simp)
    simp only [List.mem_range] at ha hb
    interval_cases a <;> interval_cases b <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h (by decide)

/-- Jobs of lengths `1` and `2`, unit weights, job `1` before job `0`, bound `K`. -/
private abbrev forced (K : ℕ) : PrecedenceUnitWeightCompletionInstance :=
  ([(1, 1), (2, 1)], [(1, 0)], K)

/-- The order `1, 0` completes at `2` and `3`: total `5`; the reverse would cost `4`. -/
example : WeightedCompletion (forced 5).1 [1, 0] = 5 ∧
    WeightedCompletion (forced 5).1 [0, 1] = 4 := by decide

/-- With bound `5`, the forced order `1, 0` is feasible. -/
private theorem forced_five : PrecedenceUnitWeightCompletionFeasible (forced 5) :=
  ⟨[1, 0], by decide, by decide, by decide⟩

/-- With bound `4`, only the reverse order fits, and it breaks the precedence. -/
private theorem forced_four : ¬ PrecedenceUnitWeightCompletionFeasible (forced 4) := by
  rintro ⟨order, hp, hprec, hK⟩
  rcases perm_two order hp with rfl | rfl
  · exact absurd (hprec (1, 0) (by simp)) (by decide)
  · revert hK; decide

private theorem forced_wellFormed (K : ℕ) (hK : 0 < K) : WellFormed (forced K) :=
  ⟨by unfold PrecedenceWeightedCompletion.WellFormed; simp, by simp, hK⟩

/-- The decision problem accepts the encoding of `forced 5`. -/
example : precedenceUnitWeightCompletionDec (bitEncode (forced 5)) = true := by
  simp [precedenceUnitWeightCompletionDec, bitDecode_bitEncode, forced_wellFormed 5 (by decide),
    forced_five]

/-- It rejects the encoding of the well-formed instance `forced 4`. -/
example : WellFormed (forced 4) ∧
    precedenceUnitWeightCompletionDec (bitEncode (forced 4)) = false :=
  ⟨forced_wellFormed 4 (by decide), by
    simp [precedenceUnitWeightCompletionDec, bitDecode_bitEncode, forced_four]⟩

/-- Malformed: a job of weight `2`, though its cost `2` meets the bound. -/
example : PrecedenceUnitWeightCompletionFeasible (([(1, 2)], [], 2) :
      PrecedenceUnitWeightCompletionInstance) ∧
    ¬ WellFormed (([(1, 2)], [], 2) : PrecedenceUnitWeightCompletionInstance) :=
  ⟨⟨[0], by decide, by decide, by decide⟩, fun h => absurd (h.2.1 (1, 2) (by simp)).2 (by decide)⟩

/-- Malformed: the bound `0`, a job of length `0`, or a pair from a job to itself. -/
example : ¬ WellFormed (([(1, 1)], [], 0) : PrecedenceUnitWeightCompletionInstance) ∧
    ¬ WellFormed (([(0, 1)], [], 1) : PrecedenceUnitWeightCompletionInstance) ∧
    ¬ WellFormed (([(1, 1)], [(0, 0)], 1) : PrecedenceUnitWeightCompletionInstance) := by
  unfold WellFormed PrecedenceWeightedCompletion.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : precedenceUnitWeightCompletionDec [true] = false := by
  have h : bitDecode (α := PrecedenceUnitWeightCompletionInstance) [true] = none := rfl
  simp [precedenceUnitWeightCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletion
