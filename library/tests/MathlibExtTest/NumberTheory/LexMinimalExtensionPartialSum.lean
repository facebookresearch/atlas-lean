/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LexMinimalExtensionMonoid

/-! # Tests for the partial-sum criterion for lex-minimal extensions -/

open MetaMathlibExt

private theorem one_prefix (η : ℕ → ℕ) (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hij : i + j ≤ 1) :
    (∑ l ∈ Finset.range i, η l) + (∑ l ∈ Finset.range j, η l) ≤
      ∑ l ∈ Finset.range (i + j), η l := by omega

-- The constant-one sequence is independently lex-minimal by the greedy condition.
private theorem one_lex_min : IsLexMinimalExtensionOf (fun _ => 1) 1 := by
  apply isLexMinimalExtensionOf_of_greedy (by decide)
  · intro k n hkn _
    simp [Finset.sum_const, Nat.sub_sub_self hkn]
  · intro j _ k hk hkj
    simp [Finset.sum_const, show j - (j + 1 - k) = k - 1 by omega]
    omega
  · intro j hj
    exact ⟨1, le_rfl, hj, by simp⟩

-- At length three both sides of the tight split (1, 2) are independently 3.
example :
    (∑ _l ∈ Finset.range 1, (1 : ℕ)) + (∑ _l ∈ Finset.range 2, (1 : ℕ)) = 3 ∧
      (∑ _l ∈ Finset.range 3, (1 : ℕ)) = 3 := by decide

-- For the increasing sequence 0, 1, 2, …, the length-two split is strict.
private theorem increasing_not_tight :
    ¬ ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ i + j = 2 ∧
      (∑ l ∈ Finset.range i, l) + (∑ l ∈ Finset.range j, l) = ∑ l ∈ Finset.range 2, l := by
  rintro ⟨i, j, hi, hj, hij, ht⟩
  have hi' : i = 1 := by omega
  have hj' : j = 1 := by omega
  subst i j
  simp [Finset.sum_range_succ] at ht

-- Clients of both the positive and negative sides of the criterion.
example (r : ℕ) (hr : 1 < r) :
    ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ i + j = r ∧
      (∑ _l ∈ Finset.range i, (1 : ℕ)) + (∑ _l ∈ Finset.range j, (1 : ℕ)) =
        ∑ _l ∈ Finset.range r, (1 : ℕ) :=
  ((isLexMinimalExtensionOf_iff_forall_lt le_rfl (one_prefix _)).mp one_lex_min r hr).2

example : ¬ IsLexMinimalExtensionOf (fun n => n) 1 := by
  intro h
  exact increasing_not_tight
    (((isLexMinimalExtensionOf_iff_forall_lt le_rfl (one_prefix _)).mp h 2 (by decide)).2)
