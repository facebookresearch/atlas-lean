/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingTwoProcessorsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingTwoProcessors

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MultiprocessorSchedulingTwoProcessorsInstance) :
    multiprocessorSchedulingTwoProcessorsDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiprocessorSchedulingTwoProcessorsFeasible i := by
  simp [multiprocessorSchedulingTwoProcessorsDec, bitDecode_bitEncode]

open MultiprocessorScheduling (MultiprocessorSchedulingFeasible running taskLength)

/-- Unit tasks, two processors, deadline `1`. -/
private abbrev unit (n : ℕ) : MultiprocessorSchedulingTwoProcessorsInstance :=
  (List.replicate n 1, 2, 1)

/-- Two unit tasks run side by side on the two processors. -/
private theorem two_feasible : MultiprocessorSchedulingTwoProcessorsFeasible (unit 2) :=
  ⟨fun _ => 0, fun _ => (Finset.card_le_univ _).trans (by simp), fun t => by fin_cases t <;> decide⟩

/-- Three unit tasks due at `1` all start at `0`, three tasks on two processors. -/
private theorem three_infeasible : ¬ MultiprocessorSchedulingTwoProcessorsFeasible (unit 3) := by
  rintro ⟨σ, hm, hD⟩
  have hr : running (unit 3) σ 0 = Finset.univ := by
    ext t
    have := hD t
    have hl : taskLength (unit 3) t = 1 := by fin_cases t <;> rfl
    change σ t + taskLength (unit 3) t ≤ 1 at this
    rw [hl] at this
    simp only [Finset.mem_univ, iff_true]
    simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, hl]
    omega
  have := hm 0
  rw [hr] at this
  exact absurd this (by decide)

/-- The decision problem accepts the encoding of `unit 2`. -/
example : multiprocessorSchedulingTwoProcessorsDec (bitEncode (unit 2)) = true := by
  have hw : WellFormed (unit 2) := by unfold WellFormed MultiprocessorScheduling.WellFormed; decide
  simp [multiprocessorSchedulingTwoProcessorsDec, bitDecode_bitEncode, hw, two_feasible]

/-- It rejects the encoding of the well-formed instance `unit 3`. -/
example : WellFormed (unit 3) ∧
    multiprocessorSchedulingTwoProcessorsDec (bitEncode (unit 3)) = false := by
  refine ⟨by unfold WellFormed MultiprocessorScheduling.WellFormed; decide, ?_⟩
  simp [multiprocessorSchedulingTwoProcessorsDec, bitDecode_bitEncode, three_infeasible]

/-- Malformed: three processors, though the instance is feasible. -/
example : MultiprocessorSchedulingFeasible (([1, 1, 1], 3, 1) :
      MultiprocessorSchedulingTwoProcessorsInstance) ∧
    ¬ WellFormed (([1, 1, 1], 3, 1) : MultiprocessorSchedulingTwoProcessorsInstance) :=
  ⟨⟨fun _ => 0, fun _ => (Finset.card_le_univ _).trans (by simp),
    fun t => by fin_cases t <;> decide⟩,
    by unfold WellFormed MultiprocessorScheduling.WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiprocessorSchedulingTwoProcessorsDec [true] = false := by
  have h : bitDecode (α := MultiprocessorSchedulingTwoProcessorsInstance) [true] = none := rfl
  simp [multiprocessorSchedulingTwoProcessorsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingTwoProcessors
