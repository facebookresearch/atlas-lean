/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CommaSequenceCommaNotReachUncoveredCard
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Digits.CommaDangerSuccessor

/-!
# Tests for uncovered non-escaping comma values

The base-five interval at exponent four has the uncovered values `602` and `608`:
`602` steps to the terminal value `616`, and `608` is terminal. The cardinality theorem
also counts the three positive triangular-number differences in base nine for every
exponent at least three.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
Lemma 16 (`jis-2025-25.5.5-lem-16`).
-/

namespace MathlibExtTest.NumberTheory.CommaSequenceCommaNotReachUncoveredCard

open MetaMathlibExt Relation Finset

private def notReach (b k v : ℕ) : Prop :=
  b ^ k - b ^ 2 ≤ v ∧ v < b ^ k ∧
    ∀ t, ReflTransGen (IsCommaSucc b) v t → t < b ^ k

open Classical in
private noncomputable def uncovered (b k : ℕ) : Finset ℕ :=
  (Ico (b ^ k - b ^ 2) (b ^ k)).filter fun w => notReach b k w ∧
    ¬ ∃ r < b - 1, ∃ s < b - 1,
      notReach (b - 1) k ((b - 1) ^ k - (b - 1) ^ 2 + r * (b - 1) + s) ∧
        w = b ^ k - b ^ 2 + (r + 1) * b + s

private theorem terminal616 (t : ℕ) : ¬ IsCommaSucc 5 616 t := by
  rw [isCommaSucc_iff_near_pow (k := 4) (by decide) (by decide) (by decide) (by decide)]
  norm_num
  omega

open Classical in
private theorem mem602 : 602 ∈ uncovered 5 4 := by
  change 602 ∈ (Ico 600 625).filter _
  rw [mem_filter]
  refine ⟨by decide, ⟨⟨by decide, by decide, ?_⟩, ?_⟩⟩
  · intro t ht
    rcases ht.cases_head with rfl | ⟨m, hm, hmt⟩
    · decide
    · rw [isCommaSucc_iff_near_pow (k := 4) (by decide) (by decide) (by decide) (by decide)] at hm
      norm_num at hm
      obtain rfl : m = 616 := by omega
      rcases hmt.cases_head with rfl | ⟨u, hu, _⟩
      · decide
      · exact (terminal616 u hu).elim
  · rintro ⟨r, _, s, _, _, he⟩
    norm_num at he
    omega

open Classical in
private theorem mem608 : 608 ∈ uncovered 5 4 := by
  change 608 ∈ (Ico 600 625).filter _
  rw [mem_filter]
  refine ⟨by decide, ⟨⟨by decide, by decide, ?_⟩, ?_⟩⟩
  · intro t ht
    rcases ht.cases_head with rfl | ⟨m, hm, _⟩
    · decide
    · rw [isCommaSucc_iff_near_pow (k := 4) (by decide) (by decide) (by decide) (by decide)] at hm
      norm_num at hm
      omega
  · rintro ⟨r, _, s, hs, hn, he⟩
    norm_num at hs he
    obtain rfl : r = 0 := by omega
    obtain rfl : s = 3 := by omega
    have hstep : IsCommaSucc 4 243 256 := by
      rw [isCommaSucc_iff_near_pow (k := 4) (by decide) (by decide) (by decide) (by decide)]
      decide
    exact (Nat.lt_irrefl 256) (hn.2.2 256 (.single hstep))

public section

example : 602 ∈ uncovered 5 4 ∧ 608 ∈ uncovered 5 4 := ⟨mem602, mem608⟩

open Classical in
example :
    let notReach : ℕ → ℕ → Prop := fun c v =>
      c ^ 4 - c ^ 2 ≤ v ∧ v < c ^ 4 ∧
        ∀ t, ReflTransGen (IsCommaSucc c) v t → t < c ^ 4
    ((Ico (5 ^ 4 - 5 ^ 2) (5 ^ 4)).filter fun w => notReach 5 w ∧
      ¬ ∃ r < 5 - 1, ∃ s < 5 - 1,
        notReach (5 - 1) ((5 - 1) ^ 4 - (5 - 1) ^ 2 + r * (5 - 1) + s) ∧
          w = 5 ^ 4 - 5 ^ 2 + (r + 1) * 5 + s).card = 2 := by
  have h := commaNotReach_uncovered_card 5 4 (by decide) (by decide)
  have hd : ((range 6 ×ˢ range 6).filter fun p =>
      1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 * (p.1 + 1) / 2 - p.2 * (p.2 + 1) / 2 = 5).card = 2 := by
    decide
  exact h.trans hd

open Classical in
example (k : ℕ) (hk : 3 ≤ k) :
    let notReach : ℕ → ℕ → Prop := fun c v =>
      c ^ k - c ^ 2 ≤ v ∧ v < c ^ k ∧
        ∀ t, ReflTransGen (IsCommaSucc c) v t → t < c ^ k
    ((Ico (9 ^ k - 9 ^ 2) (9 ^ k)).filter fun w => notReach 9 w ∧
      ¬ ∃ r < 9 - 1, ∃ s < 9 - 1,
        notReach (9 - 1) ((9 - 1) ^ k - (9 - 1) ^ 2 + r * (9 - 1) + s) ∧
          w = 9 ^ k - 9 ^ 2 + (r + 1) * 9 + s).card = 3 := by
  have h := commaNotReach_uncovered_card 9 k (by decide) hk
  have hd : ((range 10 ×ˢ range 10).filter fun p =>
      1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 * (p.1 + 1) / 2 - p.2 * (p.2 + 1) / 2 = 9).card = 3 := by
    decide
  exact h.trans hd

end

end MathlibExtTest.NumberTheory.CommaSequenceCommaNotReachUncoveredCard
