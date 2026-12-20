/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Perm.DescentSet

open Equiv.Perm

-- The empty permutation is counted by both statistics.
example : descentExactCount 0 ∅ = 1 := by
  have h := descentExactCount_eq_sum 0 ∅
  have hu : descentSubsetCount 0 ∅ = 1 := by rw [descentSubsetCount_eq_multinomial]; decide
  simpa [hu] using h

private lemma count_blocks {n : ℕ} (S : Finset (Fin (n - 1))) (c : Composition n)
    (hS : (compositionAsSetEquiv n) c.toCompositionAsSet = S) :
    descentSubsetCount n S = Nat.multinomial Finset.univ c.blocksFun := by
  rw [descentSubsetCount_eq_multinomial, ← hS, Equiv.symm_apply_apply,
    show c.toCompositionAsSet.toComposition = c from (compositionEquiv n).left_inv c]

-- Stanley, Example 2.2.4 (p. 229): the one-based cuts {1, 5} split eight letters as 1 + 4 + 3.
example : descentExactCount 8 {0, 4} = 217 := by
  have both : descentSubsetCount 8 {0, 4} = 280 := by
    rw [count_blocks _ ⟨[1, 4, 3], by simp, by decide⟩ (by decide)]; decide
  have first : descentSubsetCount 8 {0} = 8 := by
    rw [count_blocks _ ⟨[1, 7], by simp, by decide⟩ (by decide)]; decide
  have fifth : descentSubsetCount 8 {4} = 56 := by
    rw [count_blocks _ ⟨[5, 3], by simp, by decide⟩ (by decide)]; decide
  have none : descentSubsetCount 8 ∅ = 1 := by
    rw [count_blocks _ ⟨[8], by simp, by decide⟩ (by decide)]; decide
  have h := descentExactCount_eq_sum 8 {0, 4}
  have hp : ({0, 4} : Finset (Fin (8 - 1))).powerset = {∅, {0}, {4}, {0, 4}} := by decide
  rw [hp] at h
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at h
  rw [none, first, fifth, both] at h
  exact_mod_cast h.trans (by decide : _ = (217 : ℤ))
