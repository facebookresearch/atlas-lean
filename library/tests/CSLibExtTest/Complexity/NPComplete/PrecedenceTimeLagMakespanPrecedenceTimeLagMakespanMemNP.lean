/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PrecedenceTimeLagMakespanPrecedenceTimeLagMakespanMemNP
import Mathlib.Tactic.FinCases

/-!
# Tests for NP membership of scheduling with precedence time lags

The tests compare bounded-certificate acceptance on a feasible schedule with several rejected
inputs, including a tight makespan and malformed precedence relations.
-/

namespace CSLibExtTest.Complexity.NPComplete.PrecedenceTimeLagMakespan

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PrecedenceTimeLagMakespan

private abbrev threeJobs (k : ℕ) : PrecedenceTimeLagMakespanInstance :=
  ([1, 1, 1], [(0, 1), (1, 2), (0, 2)], 2, k)

private theorem accepted : precedenceTimeLagMakespanDec (bitEncode (threeJobs 7)) = true := by
  classical
  simp only [precedenceTimeLagMakespanDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp, by simp, @IsStrictOrder.mk _ _ ⟨?_⟩ ⟨?_⟩⟩, fun j => 3 * j.val, ⟨?_, ?_⟩,
    ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [Prec]
  · intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [Prec]
  · intro a b hab
    change 3 * a.val = 3 * b.val at hab
    exact Fin.ext (by omega)
  · intro a b hab
    exact Nat.succ_le_of_lt hab
  · intro a b hab
    fin_cases a <;> fin_cases b <;> first | decide | simp [Prec] at hab
  · intro j
    fin_cases j <;> decide

private theorem tooShort : precedenceTimeLagMakespanDec (bitEncode (threeJobs 6)) = false := by
  classical
  simp only [precedenceTimeLagMakespanDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, σ, _, hlag, hbound⟩
  have ha : σ 0 + 1 + 2 ≤ σ 1 := hlag 0 1 (by simp [Prec, threeJobs])
  have hb : σ 1 + 1 + 2 ≤ σ 2 := hlag 1 2 (by simp [Prec, threeJobs])
  have hc : σ 2 + 1 ≤ 6 := hbound 2
  omega

private theorem rejected (i : PrecedenceTimeLagMakespanInstance) (h : ¬ WellFormed i) :
    precedenceTimeLagMakespanDec (bitEncode i) = false := by
  classical
  simp [precedenceTimeLagMakespanDec, h]

private theorem badDuration :
    precedenceTimeLagMakespanDec
      (bitEncode (([1, 2, 1], [(0, 1)], 2, 7) : PrecedenceTimeLagMakespanInstance)) = false :=
  rejected _ (fun h => (by decide : (2 : ℕ) ≠ 1) (h.1 2 (by decide)))

private theorem badEndpoint :
    precedenceTimeLagMakespanDec
      (bitEncode (([1, 1, 1], [(0, 3)], 2, 7) : PrecedenceTimeLagMakespanInstance)) = false :=
  rejected _ (fun h => (by decide : ¬ (3 : ℕ) < 3) (h.2.1 (0, 3) (by decide)).2)

private theorem badClosure :
    precedenceTimeLagMakespanDec
      (bitEncode (([1, 1, 1], [(0, 1), (1, 2)], 2, 7) : PrecedenceTimeLagMakespanInstance)) =
      false :=
  rejected _ (fun h => (by decide : ¬ ((0, 2) : ℕ × ℕ) ∈ [(0, 1), (1, 2)])
    (h.2.2.trans 0 1 2 (by simp [Prec]) (by simp [Prec])))

private theorem selfEdge :
    precedenceTimeLagMakespanDec
      (bitEncode (([1, 1, 1], [(1, 1)], 2, 7) : PrecedenceTimeLagMakespanInstance)) = false :=
  rejected _ (fun h => h.2.2.irrefl 1 (by simp [Prec]))

private theorem tooFewSlots :
    precedenceTimeLagMakespanDec
      (bitEncode (([1, 1, 1], [], 0, 2) : PrecedenceTimeLagMakespanInstance)) = false := by
  classical
  simp only [precedenceTimeLagMakespanDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, σ, hs, _, hk⟩
  have ha : σ 0 + 1 ≤ 2 := hk 0
  have hb : σ 1 + 1 ≤ 2 := hk 1
  have hc : σ 2 + 1 ≤ 2 := hk 2
  have h01 : σ 0 ≠ σ 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hs.1 h)
  have h02 : σ 0 ≠ σ 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hs.1 h)
  have h12 : σ 1 ≠ σ 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hs.1 h)
  omega

example :
    ∃ p : Polynomial ℕ, ∃ R : (List Bool × List Bool) → Bool,
      Cslib.Complexity.IsPolyTime R ∧
      (∃ w, w.length ≤ p.eval (bitEncode (threeJobs 7)).length ∧
        R (bitEncode (threeJobs 7), w)) ∧
      ∀ x ∈ [bitEncode (threeJobs 6),
          bitEncode (([1, 2, 1], [(0, 1)], 2, 7) : PrecedenceTimeLagMakespanInstance),
          bitEncode (([1, 1, 1], [(0, 3)], 2, 7) : PrecedenceTimeLagMakespanInstance),
          bitEncode (([1, 1, 1], [(0, 1), (1, 2)], 2, 7) : PrecedenceTimeLagMakespanInstance),
          bitEncode (([1, 1, 1], [(1, 1)], 2, 7) : PrecedenceTimeLagMakespanInstance),
          bitEncode (([1, 1, 1], [], 0, 2) : PrecedenceTimeLagMakespanInstance), []],
        ¬ ∃ w, w.length ≤ p.eval x.length ∧ R (x, w) := by
  obtain ⟨p, R, hR, h⟩ := precedenceTimeLagMakespan_mem_NP
  refine ⟨p, R, hR, (h _).mp accepted, fun x hx hw => ?_⟩
  have hy := (h x).mpr hw
  have hn : precedenceTimeLagMakespanDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tooShort
    · exact badDuration
    · exact badEndpoint
    · exact badClosure
    · exact selfEdge
    · exact tooFewSlots
    · rfl
  simp [hn] at hy

end CSLibExtTest.Complexity.NPComplete.PrecedenceTimeLagMakespan
