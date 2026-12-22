/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.LZ77FactorizationSize

/-!
# Tests for the size of the greedy LZ77 factorization

The text `[0, 1, 0, 1]` has the greedy factorization `[0] [1] [0, 1]`: the first two symbols
have no earlier occurrence and the last phrase copies the source starting at position `0`.
So `z = 3`, every greedy factorization has three phrases, and no factorization has fewer.
Corollaries bound `z(T)` by the length of the text through the factorization into single
symbols, and show that the empty text has `z = 0`.
-/

namespace CSLibExtTest.ComputerScience.LZ77FactorizationSize

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.LZ77

private def text : List ℕ := [0, 1, 0, 1]

private def greedy : List (List ℕ) := [[0], [1], [0, 1]]

private lemma matchAt_zero_one : StringMatching.MatchAt [0, 1] text 0 := by
  decide

/-- The phrases `[0] [1] [0, 1]` form a greedy factorization of `[0, 1, 0, 1]`. -/
theorem isGreedyFactorization_greedy : IsGreedyFactorization text greedy := by
  have hlen : greedy.length = 3 := rfl
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · rintro ⟨i, hi⟩
    rcases i with _ | _ | _ | i
    · exact ⟨by simp [greedy], Or.inl rfl⟩
    · exact ⟨by simp [greedy], Or.inl rfl⟩
    · exact ⟨by simp [greedy], Or.inr ⟨0, by simp [greedy], matchAt_zero_one⟩⟩
    · omega
  · rintro ⟨i, hi⟩
    rcases i with _ | _ | _ | i
    · show (EarlierOccurrence text [0] 0 ∧ _) ∨
        ([0].length = 1 ∧ ∀ c : List ℕ, StringMatching.MatchAt c text 0 → c ≠ [] →
          ¬EarlierOccurrence text c 0)
      right
      refine ⟨rfl, ?_⟩
      rintro c - - ⟨src, hsrc, -⟩
      omega
    · show (EarlierOccurrence text [1] 1 ∧ _) ∨
        ([1].length = 1 ∧ ∀ c : List ℕ, StringMatching.MatchAt c text 1 → c ≠ [] →
          ¬EarlierOccurrence text c 1)
      right
      refine ⟨rfl, ?_⟩
      rintro c ⟨-, hc⟩ hne ⟨src, hsrc, -, hsc⟩
      obtain ⟨a, c', rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain rfl : src = 0 := by omega
      have h1 : a = 1 := (List.cons_prefix_cons.mp hc).1
      have h0 : a = 0 := (List.cons_prefix_cons.mp hsc).1
      omega
    · show (EarlierOccurrence text [0, 1] 2 ∧
          ∀ c : List ℕ, StringMatching.MatchAt c text 2 → EarlierOccurrence text c 2 →
            c.length ≤ [0, 1].length) ∨ _
      left
      refine ⟨⟨0, by omega, matchAt_zero_one⟩, ?_⟩
      rintro c ⟨-, hc⟩ -
      have := hc.length_le
      simp [text] at this ⊢
      omega
    · omega

/-- All three conjuncts on `[0, 1, 0, 1]`: the greedy size is `3`, every greedy factorization
has three phrases, and every factorization has at least three phrases. -/
example : (∃ phrases, IsGreedyFactorization text phrases) ∧
    (∀ phrases, IsGreedyFactorization text phrases → phrases.length = 3) ∧
    (∀ phrases, IsFactorization text phrases → 3 ≤ phrases.length) := by
  obtain ⟨z, hex, huniq, hmin⟩ := exists_greedyFactorization_size_minimal text
  have hz : greedy.length = z := huniq greedy isGreedyFactorization_greedy
  simp only [greedy, List.length_cons, List.length_nil] at hz
  subst hz
  exact ⟨hex, huniq, hmin⟩

/-- No factorization of `[0, 1, 0, 1]` has only two phrases. -/
example : ∀ phrases, IsFactorization text phrases → phrases.length ≠ 2 := by
  obtain ⟨z, -, huniq, hmin⟩ := exists_greedyFactorization_size_minimal text
  have hz : greedy.length = z := huniq greedy isGreedyFactorization_greedy
  intro phrases h
  have := hmin phrases h
  rw [← hz] at this
  simp only [greedy, List.length_cons, List.length_nil] at this
  omega

/-- Splitting a text into single symbols is a factorization. -/
theorem isFactorization_singletons {α : Type*} (t : List α) :
    IsFactorization t (t.map fun a => [a]) := by
  refine ⟨?_, fun i => ⟨by simp, Or.inl (by simp)⟩⟩
  induction t with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.flatten_cons, ih, List.singleton_append]

/-- The greedy size `z(T)` is at most the length of the text. -/
example {α : Type*} (t : List α) :
    ∃ z, (∃ phrases, IsGreedyFactorization t phrases ∧ phrases.length = z) ∧ z ≤ t.length := by
  obtain ⟨z, ⟨ps, hps⟩, huniq, hmin⟩ := exists_greedyFactorization_size_minimal t
  refine ⟨z, ⟨ps, hps, huniq ps hps⟩, ?_⟩
  simpa using hmin _ (isFactorization_singletons t)

/-- The empty text has greedy size `0`, and its only greedy factorization is empty. -/
example {α : Type*} : ∀ phrases : List (List α),
    IsGreedyFactorization [] phrases → phrases = [] := by
  obtain ⟨z, -, huniq, hmin⟩ := exists_greedyFactorization_size_minimal ([] : List α)
  have hz : z ≤ 0 := hmin [] ⟨rfl, fun i => i.elim0⟩
  intro phrases h
  exact List.eq_nil_of_length_eq_zero (by have := huniq phrases h; omega)

end CSLibExtTest.ComputerScience.LZ77FactorizationSize
