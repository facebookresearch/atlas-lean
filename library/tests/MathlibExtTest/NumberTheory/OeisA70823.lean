/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA70823

/-!
# Tests for OEIS A070823

Checks the proposed factorizations at indices three, four, and five, and derives that a
failure of the proposed conditions occurs at an index greater than five.

Source: OEIS A070823, https://oeis.org/A070823; formal-conjectures
OEIS/70823.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/OEIS/70823.lean.
-/

namespace MathlibExtTest.NumberTheory.OeisA70823

open MathlibExt.NumberTheory.OeisA70823Wanted

example : a 3 ≡ 0 [MOD 3] ∧ a 3 = 2 ^ 0 * 3 ^ 2 * 1 ∧ Squarefree (1 : ℕ) := by
  exact ⟨by decide +kernel, by decide +kernel, squarefree_one⟩

example : a 4 ≡ 0 [MOD 3] ∧ a 4 = 2 ^ 3 * 3 ^ 2 * 1 ∧ Squarefree (1 : ℕ) := by
  exact ⟨by decide +kernel, by decide +kernel, squarefree_one⟩

example : a 5 ≡ 0 [MOD 3] ∧ a 5 = 2 ^ 0 * 3 ^ 5 * 1 ∧ Squarefree (1 : ℕ) := by
  exact ⟨by decide +kernel, by decide +kernel, squarefree_one⟩

example : ∃ n : ℕ, 5 < n ∧
    ¬ (a n ≡ 0 [MOD 3] ∧
      ∃ j k s : ℕ, a n = 2 ^ j * 3 ^ k * s ∧ Squarefree s) := by
  classical
  by_contra h
  apply conjecture_holds
  intro n hn
  by_cases hn5 : 5 < n
  · exact Classical.byContradiction fun hbad => h ⟨n, hn5, hbad⟩
  · have hnvals : n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hnvals with rfl | rfl | rfl
    · exact ⟨by decide +kernel, 0, 2, 1, by decide +kernel, squarefree_one⟩
    · exact ⟨by decide +kernel, 3, 2, 1, by decide +kernel, squarefree_one⟩
    · exact ⟨by decide +kernel, 0, 5, 1, by decide +kernel, squarefree_one⟩

end MathlibExtTest.NumberTheory.OeisA70823
