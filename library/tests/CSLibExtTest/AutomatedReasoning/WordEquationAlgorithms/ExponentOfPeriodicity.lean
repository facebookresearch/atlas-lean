/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.ExponentOfPeriodicity

/-! # Tests of the exponent of periodicity -/

namespace CSLibExtTest.AutomatedReasoning.WordEquationAlgorithms.ExponentOfPeriodicity

open Cslib.AutomatedReasoning.StringConstraints

-- The empty word has exponent of periodicity `0`.
example : exponentOfPeriodicity ([] : List Bool) = 0 :=
  Nat.le_zero.mp (exponentOfPeriodicity_le_length [])

-- A one-letter word has exponent of periodicity `1`.
example : exponentOfPeriodicity [true] = 1 :=
  le_antisymm (exponentOfPeriodicity_le_length [true])
    (le_exponentOfPeriodicity (u := [true]) (k := 1) (by simp) ⟨[], [], rfl⟩)

-- The square `(10)²` is a factor of `1010`, a power of a word that is not a letter.
example : 2 ≤ exponentOfPeriodicity [true, false, true, false] :=
  le_exponentOfPeriodicity (u := [true, false]) (k := 2) (by simp) ⟨[], [], rfl⟩

-- The longest block of one letter in `110` is `11`.
example : letterExponentOfPeriodicity [true, true, false] = 2 := by
  refine le_antisymm ?_
    (le_letterExponentOfPeriodicity (a := true) (k := 2) ⟨[], [false], rfl⟩)
  unfold letterExponentOfPeriodicity
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro k (hk | ⟨-, a, h⟩)
  · rw [Set.mem_singleton_iff.mp hk]
    decide
  · have hl := h.length_le
    simp only [List.length_replicate, List.length_cons, List.length_nil] at hl
    by_contra hk
    obtain rfl : k = 3 := by omega
    have h3 := h.eq_of_length (by simp)
    cases a <;> simp at h3

-- The equation `X = ε` has no nonerasing solution, and its exponent of periodicity is `0`.
private def erasing : WordEq Bool Nat := ⟨[.inr 0], []⟩

example : erasing.exponentOfPeriodicity = 0 := by
  refine erasing.exponentOfPeriodicity_eq_zero ?_
  rintro ⟨σ, hs, hne⟩
  have h0 : σ 0 ≠ [] := (hne 0).mpr (by simp [WordEq.Occurs, erasing])
  exact h0 (by simpa [WordEq.Satisfies, evalWord, erasing] using hs)

-- The equation `XX = XX`.
private def doubled : WordEq Bool Nat := ⟨[.inr 0, .inr 0], [.inr 0, .inr 0]⟩

private theorem doubled_occurs (i : Nat) : doubled.Occurs i ↔ i = 0 := by
  simp [WordEq.Occurs, doubled]

private theorem evalWord_doubled (σ : Nat → List Bool) :
    evalWord σ doubled.lhs = σ 0 ++ σ 0 := by
  simp [evalWord, doubled]

private def single (i : Nat) : List Bool := if i = 0 then [true] else []

private theorem single_nonerasing : doubled.NonerasingSolution single := by
  refine ⟨rfl, fun i => ?_⟩
  rw [doubled_occurs]
  by_cases h : i = 0 <;> simp [single, h]

-- A length-minimal solution of `XX = XX` sends `X` to one letter `c`, with solution word `cc`.
private theorem exponentOfPeriodicity_of_isLengthMinimal {σ : Nat → List Bool}
    (hσ : doubled.IsLengthMinimal σ) : exponentOfPeriodicity (evalWord σ doubled.lhs) = 2 := by
  have hle := hσ.le_length single single_nonerasing
  have hne : σ 0 ≠ [] := (hσ.solution.2 0).mpr ((doubled_occurs 0).mpr rfl)
  rw [evalWord_doubled, evalWord_doubled] at hle
  obtain ⟨c, hc⟩ : ∃ c, σ 0 = [c] := by
    match h : σ 0 with
    | [] => exact absurd h hne
    | [c] => exact ⟨c, rfl⟩
    | _ :: _ :: _ => simp [h, single] at hle
  rw [evalWord_doubled, hc]
  exact le_antisymm ((exponentOfPeriodicity_le_length _).trans (by simp))
    (le_exponentOfPeriodicity (u := [c]) (k := 2) (by simp) ⟨[], [], rfl⟩)

-- The equation `XX = XX` has exponent of periodicity `2`.
example : doubled.exponentOfPeriodicity = 2 := by
  obtain ⟨⟨σ, hσ, hval⟩, -⟩ :=
    doubled.isGreatest_exponentOfPeriodicity ⟨single, single_nonerasing⟩
  rw [← hval]
  exact exponentOfPeriodicity_of_isLengthMinimal hσ

end CSLibExtTest.AutomatedReasoning.WordEquationAlgorithms.ExponentOfPeriodicity
