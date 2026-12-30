/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Defs
import MathlibExt.Algebra.SemigroupIdentities.Internal.OrderFive.Batch1
import MathlibExt.Algebra.SemigroupIdentities.Internal.OrderFive.Batch2
import MathlibExt.Algebra.SemigroupIdentities.Internal.OrderFive.Batch3
import MathlibExt.Algebra.SemigroupIdentities.Internal.OrderFive.Batch4
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Semigroups with at most five elements

Every nonempty finite semigroup with at most five elements has a basis of identities in few
letters.
-/

public section

namespace MathlibExt.Algebra.SemigroupIdentities

namespace Internal

private theorem good_five : Good 5 (cells 5) 0 := by
  have h24 : frontBatches.length = 24 := by decide +kernel
  refine good_five_of_front fun b hb => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have h1 : frontBatches[i] = frontBatches.getD i [] := by simp [hi]
  rw [h1]
  rw [h24] at hi
  obtain h | h | h | h : i < 6 ∨ 6 ≤ i ∧ i < 12 ∨ 12 ≤ i ∧ i < 18 ∨ 18 ≤ i ∧ i < 24 := by omega
  · exact good_batches₁ i h
  · exact good_batches₂ i h.1 h.2
  · exact good_batches₃ i h.1 h.2
  · exact good_batches₄ i h.1 h.2

end Internal

open Internal

/-- A nonempty finite semigroup with at most five elements has a basis of identities in few
letters. -/
theorem fewLetterBased_of_card_le_five {S : Type} [Semigroup S] [Finite S] [Nonempty S]
    (h : Nat.card S ≤ 5) : FewLetterBased S := by
  have h0 : 0 < Nat.card S := Nat.card_pos
  rcases Nat.lt_or_ge 4 (Nat.card S) with h4 | h4
  · exact fewLetterBased_of_good (n := 5) (by omega) (by omega) good_five
  · exact fewLetterBased_of_good rfl h0 (good_of_le_four h0 h4)

end MathlibExt.Algebra.SemigroupIdentities
