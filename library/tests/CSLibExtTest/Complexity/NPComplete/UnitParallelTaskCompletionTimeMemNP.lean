/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitParallelTaskCompletionTimeMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# UNIT-TIME PARALLEL-TASK SCHEDULING NP membership tests

The tests decide an instance whose two small tasks share a time step, an instance whose two large
tasks cannot share one and whose bound leaves no room to run them one after the other, an instance
without tasks, two malformed instances and an undecodable bit string, and they extract the verifier
that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitParallelTaskCompletionTimeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitParallelTaskCompletionTime

-- Two processors and tasks of sizes 1, 1 and 2 with bound 5: the small tasks run at time 0 and
-- the large one at time 1, for a total completion time of 1 + 1 + 2 = 4.
private def small : UnitParallelTaskInstance := (2, [1, 1, 2], 5)

private theorem small_accepted : unitParallelTaskCompletionTimeDec (bitEncode small) = true := by
  classical
  simp only [unitParallelTaskCompletionTimeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [small, WellFormed], ![0, 0, 1], fun t => ?_, by decide⟩
  rcases t with _ | _ | t
  · decide
  · decide
  · have h : (Finset.univ.filter fun j : Fin 3 => (![0, 0, 1] : Fin 3 → ℕ) j = t + 2) = ∅ := by
      ext j
      fin_cases j <;> simp
    change ((Finset.univ.filter fun j : Fin 3 => (![0, 0, 1] : Fin 3 → ℕ) j = t + 2).sum
      fun j => [1, 1, 2].get j) ≤ 2
    rw [h, Finset.sum_empty]
    exact Nat.zero_le _

-- Two processors and two tasks of size 2 with bound 2: the bound makes both tasks start at time 0,
-- where they would need four processors.
private def large : UnitParallelTaskInstance := (2, [2, 2], 2)

private theorem large_rejected : unitParallelTaskCompletionTimeDec (bitEncode large) = false := by
  classical
  simp only [unitParallelTaskCompletionTimeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, s, hload, htot⟩
  change ∑ j : Fin 2, (s j + 1) ≤ 2 at htot
  rw [Fin.sum_univ_two] at htot
  have h₀ : s (0 : Fin 2) = 0 := by omega
  have h₁ : s (1 : Fin 2) = 0 := by omega
  have hs : s = ![0, 0] := funext fun j => by
    fin_cases j
    · exact h₀
    · exact h₁
  subst hs
  exact absurd (hload 0) (by decide)

-- Without tasks, the empty schedule has total completion time `0`.
example : unitParallelTaskCompletionTimeDec
    (bitEncode ((1, [], 1) : UnitParallelTaskInstance)) = true := by
  classical
  simp only [unitParallelTaskCompletionTimeDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], fun j => j.elim0, fun t => by simp, by simp⟩

-- A task of size `0` and a bound `0` make an instance malformed.
example : unitParallelTaskCompletionTimeDec
    (bitEncode ((2, [0], 1) : UnitParallelTaskInstance)) = false := by
  classical
  simp [unitParallelTaskCompletionTimeDec, WellFormed]

example : unitParallelTaskCompletionTimeDec
    (bitEncode ((2, [1], 0) : UnitParallelTaskInstance)) = false := by
  classical
  simp [unitParallelTaskCompletionTimeDec, WellFormed]

example : unitParallelTaskCompletionTimeDec [true] = false := by
  have hd : bitDecode (α := UnitParallelTaskInstance) [true] = none := rfl
  simp [unitParallelTaskCompletionTimeDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode small).length ∧
      R (bitEncode small, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode large).length →
      R (bitEncode large, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := unitParallelTaskCompletionTime_mem_NP
  refine ⟨p, R, hR, (h _).mp small_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode large, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [large_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.UnitParallelTaskCompletionTimeMemNP
