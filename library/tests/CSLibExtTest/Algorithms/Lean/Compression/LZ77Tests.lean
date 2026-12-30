/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.LZ77FactorizationSize
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases

/-!
# Tests: LZ77 factorizations

The greedy factorization `a | aaa` of `aaaa`, whose second phrase copies the occurrence at start
`0`, which overlaps it; the factorization of `aaaa` into four single letters, which is not greedy;
the greedy factorization `a | b` of `ab`, whose second phrase is a single letter at a later start;
and the empty text, whose only factorization has no phrases.
-/

public section

set_option autoImplicit false

namespace CSLibExtTest.Algorithms.Lean.Compression.LZ77Tests

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.LZ77

/-- `aaa` occurs in `aaaa` at start `0`, before start `1`, overlapping the occurrence at `1`. -/
example : EarlierOccurrence ['a', 'a', 'a', 'a'] ['a', 'a', 'a'] 1 :=
  ⟨0, Nat.one_pos, Nat.zero_le _, ['a'], rfl⟩

/-- Nothing occurs before start `0`. -/
example (text phrase : List Char) : ¬EarlierOccurrence text phrase 0 :=
  fun ⟨_, h, _⟩ => Nat.not_lt_zero _ h

/-- The greedy factorization of `aaaa` is `a | aaa`. -/
example : IsGreedyFactorization ['a', 'a', 'a', 'a'] [['a'], ['a', 'a', 'a']] := by
  refine ⟨⟨rfl, fun i => ?_⟩, fun i => ?_⟩
  · fin_cases i
    · exact ⟨by simp, Or.inl rfl⟩
    · exact ⟨by simp, Or.inr ⟨0, by simp, Nat.zero_le _, ['a'], rfl⟩⟩
  · fin_cases i
    · right
      refine ⟨rfl, fun c _ _ ⟨s, hs, _⟩ => ?_⟩
      simp at hs
    · left
      refine ⟨⟨0, by simp, Nat.zero_le _, ['a'], rfl⟩, fun c hc _ => ?_⟩
      have := hc.2.length_le
      simpa using this

/-- Four single letters factorize `aaaa`. -/
example : IsFactorization ['a', 'a', 'a', 'a'] [['a'], ['a'], ['a'], ['a']] :=
  ⟨rfl, fun i => by fin_cases i <;> exact ⟨by simp, Or.inl rfl⟩⟩

/-- The factorization into four single letters is not greedy: at start `1`, the prefix `aaa`
occurs earlier and is longer than the phrase `a`. -/
example : ¬IsGreedyFactorization ['a', 'a', 'a', 'a'] [['a'], ['a'], ['a'], ['a']] := by
  rintro ⟨-, h⟩
  rcases h ⟨1, by simp⟩ with ⟨-, hmax⟩ | ⟨-, hno⟩
  · have := hmax ['a', 'a', 'a'] ⟨by simp, [], rfl⟩ ⟨0, by simp, Nat.zero_le _, ['a'], rfl⟩
    simp at this
  · exact hno ['a'] ⟨by simp, ['a', 'a'], rfl⟩ (by simp)
      ⟨0, by simp, Nat.zero_le _, ['a', 'a', 'a'], rfl⟩

/-- The greedy factorization of `ab` is `a | b`: no nonempty prefix of `b` occurs at start `0`. -/
example : IsGreedyFactorization ['a', 'b'] [['a'], ['b']] := by
  refine ⟨⟨rfl, fun i => ?_⟩, fun i => ?_⟩
  · fin_cases i <;> exact ⟨by simp, Or.inl rfl⟩
  · fin_cases i
    · right
      refine ⟨rfl, fun c _ _ ⟨s, hs, _⟩ => ?_⟩
      simp at hs
    · right
      refine ⟨rfl, fun c ⟨_, ⟨t, ht⟩⟩ hc ⟨s, hs, _, ⟨u, hu⟩⟩ => ?_⟩
      have hs0 : s = 0 := by simpa using hs
      subst hs0
      obtain _ | ⟨x, c⟩ := c
      · exact hc rfl
      · simp only [List.drop_zero, List.cons_append] at hu
        simp at ht
        obtain ⟨rfl, -⟩ := ht
        simp at hu

/-- The empty list of phrases is a greedy factorization of the empty text. -/
example : IsGreedyFactorization ([] : List Char) [] :=
  ⟨⟨rfl, fun i => i.elim0⟩, fun i => i.elim0⟩

/-- Every factorization of the empty text is the empty list of phrases. -/
example (phrases : List (List Char)) (h : IsFactorization [] phrases) : phrases = [] := by
  obtain ⟨hflat, hne⟩ := h
  cases phrases with
  | nil => rfl
  | cons p ps =>
    exact absurd (List.flatten_eq_nil_iff.mp hflat p (by simp)) (hne ⟨0, by simp⟩).1

end CSLibExtTest.Algorithms.Lean.Compression.LZ77Tests
