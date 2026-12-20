/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.ZeroFreeRegularExpressions

/-!
# Tests for zero-free regular expressions
-/

open RegularExpression

-- A zero buried inside a star is still a forbidden occurrence, even though the star accepts ε.
example : ¬ ((char 0 + (1 * (0 : RegularExpression ℕ).star)).ZeroFree) :=
  fun h => h.2.2

-- The alphabet can be empty: the star of zero normalizes to an expression denoting {ε}.
example : ∃ r : RegularExpression Empty, r.ZeroFree ∧ r.matches' = 1 := by
  obtain ⟨r, hr, he⟩ := exists_zeroFree_of_nonempty
    (r := (0 : RegularExpression Empty).star) ⟨[], Language.nil_mem_kstar _⟩
  exact ⟨r, hr, by simpa using he⟩

-- A zero letter is allowed, unlike the zero constructor. No finite alphabet is needed.
example : Set.Nonempty ((char (0 : ℕ) * (char 1 + 1).star).matches') :=
  ZeroFree.matches_nonempty ⟨trivial, trivial, trivial⟩

-- Normalization also applies over ℕ when the input itself is not zero-free.
example (n : ℕ) : ∃ r : RegularExpression ℕ, r.ZeroFree ∧ r.matches' = (char n).matches' := by
  have hn : [n] ∈ (0 + char n).matches' := (Language.mem_add _ _ _).2 (Or.inr (Set.mem_singleton _))
  obtain ⟨r, hr, he⟩ := exists_zeroFree_of_nonempty (r := 0 + char n) ⟨[n], hn⟩
  exact ⟨r, hr, by simpa using he⟩

-- No zero-free expression can represent the empty language, even on an empty alphabet.
example : ¬ ∃ r : RegularExpression Empty, r.ZeroFree ∧ r.matches' = 0 := by
  rintro ⟨r, hr, he⟩
  exact hr.matches_nonempty.ne_empty he

-- Exercise the DFA-based notion of regularity on the singleton language {ε}.
example : ∃ r : RegularExpression Bool, r.ZeroFree ∧ r.matches' = 1 :=
  Cslib.Language.IsRegular.exists_zeroFree_regex Cslib.Language.IsRegular.one
    ⟨[], Language.nil_mem_one⟩

#print axioms RegularExpression.ZeroFree.matches_nonempty
#print axioms RegularExpression.exists_zeroFree_of_nonempty
#print axioms Cslib.Language.IsRegular.exists_zeroFree_regex
