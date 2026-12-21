/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.PisaPositionReconstruction
-- Use the already constructed period-doubling word and its fixed-point certificate.
import all MathlibExtTest.Combinatorics.Words.PisaRelativePosition

/-! # Recognizing the period-doubling word from two occurrence sequences -/

open MetaMathlibExt MetaMathlibExt.pisa_relativePosition_of_letterPosition_b

-- No substitution assumption on v: its numerical position law identifies the whole stream.
private lemma recognize {v : ℕ → Bool} (hv : BothLettersInfinite v) :
    v = periodDoubling ↔ ∀ n, 1 ≤ n →
      letterPosition v false n = 2 * letterPosition v true n + 1 := by
  obtain ⟨posB, _, unique⟩ := pisa_letterPosition_identity 1 0 2 le_rfl (by decide)
    periodDoubling_fixed (periodDoubling_even 0)
  constructor
  · rintro rfl n hn
    have h := posB n hn; norm_num at h; omega
  · intro rule
    apply unique v hv; intro n hn
    rw [relativePosition, rule n hn]; push_cast; ring

-- Positions of the fifth pair: four b's precede index 13 and four a's precede index 6.
-- The former follows from the position law without counting b's.
example {v : ℕ → Bool} (hv : BothLettersInfinite v)
    (h : ∀ n, 1 ≤ n → letterPosition v false n = 2 * letterPosition v true n + 1) :
    letterPosition v true 5 = 6 ∧ letterPosition v false 5 = 13 ∧
      ∀ j, v (2 * j) = true ∧ v (2 * j + 1) = !v j := by
  obtain rfl := (recognize hv).mpr h
  have count : Nat.count (fun i ↦ periodDoubling i = true) 6 = 4 := by
    norm_num [Nat.count_succ, periodDoubling_even 0, periodDoubling_even 1, periodDoubling_even 2,
      periodDoubling_odd 0, periodDoubling_odd 1, periodDoubling_odd 2]
  have pos : letterPosition periodDoubling true 5 = 6 := by
    rw [show 5 = 4 + 1 from rfl, letterPosition_succ, ← count]
    exact Nat.nth_count (periodDoubling_even 3)
  exact ⟨pos, by rw [h 5 (by decide), pos], fun j ↦ ⟨periodDoubling_even j,
    periodDoubling_odd j⟩⟩

-- The infinite period-doubling test is nonvacuous: a occurs at 2j, b occurs at 4j+1.
example : BothLettersInfinite periodDoubling := by
  refine ⟨Set.infinite_of_forall_exists_gt ?_, Set.infinite_of_forall_exists_gt ?_⟩
  · intro N; exact ⟨2 * (N + 1), periodDoubling_even _, by omega⟩
  · intro N; refine ⟨2 * (2 * (N + 1)) + 1, ?_, by omega⟩
    change periodDoubling _ = false; rw [periodDoubling_odd, periodDoubling_even]; rfl

-- A single a at zero has all a-positions zero (the rank-out-of-range convention).
private def oneA (i : ℕ) := decide (i = 0)
example : ¬BothLettersInfinite oneA ∧ ∀ n, 1 ≤ n → relativePosition oneA n = n := by
  have setA : {i | oneA i = true} = ({0} : Set ℕ) := by ext; simp [oneA]
  have fa : {i | oneA i = true}.Finite := setA ▸ Set.finite_singleton (0 : ℕ)
  refine ⟨fun inf ↦ inf.1 fa, ?_⟩
  intro n hn; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have pa : letterPosition oneA true (j + 1) = 0 := by
    cases j with
    | zero => exact letterPosition_one_of_head rfl
    | succ j =>
      rw [letterPosition_succ]; apply Nat.nth_of_card_le fa
      have single : fa.toFinset = {0} := by ext; simp [oneA]
      have size : fa.toFinset.card = 1 := by rw [single]; simp
      omega
  have count (j : ℕ) : Nat.count (fun i ↦ oneA i = false) (j + 1) = j := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.count_succ, ih]; simp [oneA]
  have pb : letterPosition oneA false (j + 1) = j + 1 := by
    rw [letterPosition_succ]; nth_rw 1 [← count j]; exact Nat.nth_count (by simp [oneA])
  rw [relativePosition_eq_sub, pa, pb]; simp

-- A genuinely negative coefficient: a ↦ ab, b ↦ aaa gives p_b(n) = 3 p_a(n) - n + 2.
example {w : ℕ → Bool} (fix : IsSubstitutionImage
    (fun x : Bool ↦ if x then [true,false] else [true,true,true]) w w) (head : w 0 = true) :
    letterPosition w false 1 = 1 ∧ ∀ n, 1 ≤ n → (letterPosition w false n : ℤ) =
      3 * letterPosition w true n - n + 2 := by
  obtain ⟨p, _, _⟩ := pisa_letterPosition_identity 1 0 3 le_rfl (by decide) fix head
  have one := p 1 le_rfl; rw [letterPosition_one_of_head head] at one
  refine ⟨by omega, ?_⟩
  intro n hn; have eq := p n hn; push_cast at eq; omega
