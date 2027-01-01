/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.SuccinctRank
import CSLibExt.Algorithms.Lean.DataStructures.SuccinctRankSelect
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.IntervalCases

/-!
# Tests for rank and select queries on the word RAM

* A one-bit vector in one-bit words: two fixed programs answer every rank and select query on a
  memory of two cells whose second cell is the bit.
* Three bits in two-bit words: the packing with the least significant bit first.
* `AnswersWithin` fails for a wrong answer, for a changed memory and for a time bound that is too
  small.
-/

namespace CSLibExtTest.Algorithms.Lean.DataStructures.SuccinctRankSelect

open Cslib.Algorithms.Lean.SuccinctRankSelect
open Cslib.Algorithms.Lean.CellProbe.SuccinctRank (rank IsSelectAnswer)
open Cslib.Computability.Machines.WordRAM

-- Return the argument `0` unchanged; otherwise load cell `1`.
private def rankProgram : List Instruction := [.branch 0 3 1, .literal 1 1, .load 0 1]

private def memory (B : Fin 1 → Bool) : Fin 2 → BitVec 1 := ![0, BitVec.ofBool (B 0)]

example (B : Fin 1 → Bool) (i : Fin 1) : ∃ h : 1 + (i : ℕ) / 1 < 2,
    (memory B ⟨1 + i / 1, h⟩).getLsbD (i % 1) = B i := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine ⟨by decide, ?_⟩
  cases h : B 0 <;> simp [memory, h]

example (B : Fin 1 → Bool) (i : ℕ) (hi : i ≤ 1) :
    AnswersWithin rankProgram 3 (memory B) i (rank B i) := by
  interval_cases i
  · exact ⟨1, by decide, _, by simp [rankProgram, runExact_succ, runExact_zero, step_branch]; rfl,
      by simp, by simp⟩
  · refine ⟨3, le_rfl, _, by
      simp [rankProgram, runExact_succ, runExact_zero, step_branch, step_literal, step_load]; rfl,
      ?_, rfl⟩
    cases h : B 0 <;> simp [memory, rank, h]

-- The only position is `1`, so the empty program answers select.
example (B : Fin 1 → Bool) (j k : ℕ) (h : IsSelectAnswer B j k) :
    AnswersWithin [] 0 (memory B) j k := by
  obtain ⟨hk1, hk, h1, h2⟩ := h
  obtain rfl : k = 1 := by omega
  have : rank B 1 ≤ 1 := by simp only [rank]; cases h : B 0 <;> simp [h]
  obtain rfl : j = 1 := by omega
  exact ⟨0, le_rfl, _, by simp [runExact_zero]; rfl, by simp, rfl⟩

example : ∀ (B : Fin 3 → Bool) (i : Fin 3), ∃ h : 1 + (i : ℕ) / 2 < 3,
    ((![0, BitVec.ofBool (B 1) ++ BitVec.ofBool (B 0), BitVec.ofBool false ++ BitVec.ofBool (B 2)] :
      Fin 3 → BitVec 2) ⟨1 + i / 2, h⟩).getLsbD (i % 2) = B i := by decide

-- The empty program returns its argument `2`, not `3`.
example : ¬ AnswersWithin (w := 3) (S := 1) [] 5 (fun _ => 0) 2 3 := by
  rintro ⟨t, -, s, hs, hv, -⟩
  cases t <;> simp [runExact_zero, runExact_succ] at hs
  subst hs
  simp at hv

-- Register `0` holds the right value, but cell `0` was overwritten.
example : ¬ AnswersWithin (w := 3) (S := 1) [.store 1 0] 5 (fun _ => 0) 2 2 := by
  rintro ⟨t, -, s, hs, hv, hm⟩
  rcases t with _ | _ | t <;> simp [runExact_zero, runExact_succ, step_store] at hs
  subst hs
  simpa using congrFun hm 0

-- One instruction does not fit in zero steps.
example : ¬ AnswersWithin (w := 3) (S := 1) [.literal 0 1] 0 (fun _ => 0) 1 1 := by
  rintro ⟨t, ht, s, hs, -⟩
  obtain rfl : t = 0 := by omega
  simp [runExact_zero] at hs

end CSLibExtTest.Algorithms.Lean.DataStructures.SuccinctRankSelect
