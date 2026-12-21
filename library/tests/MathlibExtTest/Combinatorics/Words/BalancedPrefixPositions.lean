/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.BalancedPrefixPositions

/-! # Tests for occurrence positions under a balanced prefix -/

namespace MetaMathlibExt

-- Ranks start at one, and the empty prefix changes neither rank nor position.
example {w : ℕ → Bool} (hw : BothLettersInfinite w) (n : ℕ) (hn : 1 ≤ n) :
    letterPosition ([] ++ₛ w) true n = letterPosition w true n ∧
      letterPosition ([] ++ₛ w) false n = letterPosition w false n ∧
      relativePosition ([] ++ₛ w) n = relativePosition w n := by
  simpa only [Nat.add_zero, Nat.mul_zero] using
    letterPosition_prepend_equilibrious [] (k := 0) rfl (by decide) hw n hn

private def ba (i : ℕ) : Bool := decide (i % 2 = 1)

private def aab (i : ℕ) : Bool := decide (i % 3 < 2)

private theorem infinite_of_samples {w : ℕ → Bool} {t f : ℕ}
    (ht : ∀ i, w (6 * i + t) = true) (hf : ∀ i, w (6 * i + f) = false) : BothLettersInfinite w :=
  ⟨Set.infinite_of_forall_exists_gt fun n => ⟨_, ht (n + 1), by omega⟩,
   Set.infinite_of_forall_exists_gt fun n => ⟨_, hf (n + 1), by omega⟩⟩

private theorem ba_infinite : BothLettersInfinite ba := by
  apply infinite_of_samples (t := 1) (f := 0) <;> intro i <;> simp [ba] <;> omega

private theorem aab_infinite : BothLettersInfinite aab := by
  apply infinite_of_samples (t := 0) (f := 2) <;> intro i <;> simp [aab] <;> omega

private theorem position_at (w : ℕ → Bool) (α : Bool) (n j : ℕ) (h : w j = α)
    (hc : Nat.count (fun i => w i = α) j = n - 1) : letterPosition w α n = j := by
  rw [letterPosition, ← hc]
  exact Nat.nth_count h

-- After aabb, the first a and b of the tail ba… have rank three at positions 5 and 4.
example : letterPosition ([true, true, false, false] ++ₛ ba) true 3 = 5 ∧
    letterPosition ([true, true, false, false] ++ₛ ba) false 3 = 4 ∧
    relativePosition ([true, true, false, false] ++ₛ ba) 3 = -1 := by
  have a := position_at ba true 1 1 (by decide) (by decide)
  have b := position_at ba false 1 0 (by decide) (by decide)
  simpa [relativePosition, a, b] using letterPosition_prepend_equilibrious
    [true, true, false, false] (k := 2) rfl (by decide) ba_infinite 1 le_rfl

-- In the tail aab…, the second a is at 1 and the second b at 5. The difference is positive.
example : letterPosition ([false, true] ++ₛ aab) true 3 = 3 ∧
    letterPosition ([false, true] ++ₛ aab) false 3 = 7 ∧
    relativePosition ([false, true] ++ₛ aab) 3 = 4 := by
  have a := position_at aab true 2 1 (by decide) (by decide)
  have b := position_at aab false 2 5 (by decide) (by decide)
  simpa [relativePosition, a, b] using letterPosition_prepend_equilibrious
    [false, true] (k := 1) rfl (by decide) aab_infinite 2 (by decide)

-- Even length is not enough: prepending aa gives positions 1 and 4 at rank two, not 3 and 2.
example : ¬ IsEquilibriousWord ([true, true].map fun x => if x then 0 else 1) ∧
    relativePosition ([true, true] ++ₛ ba) 2 ≠ relativePosition ba 1 := by
  have a := position_at ([true, true] ++ₛ ba) true 2 1 (by decide) (by decide)
  have b := position_at ([true, true] ++ₛ ba) false 2 4 (by decide) (by decide)
  have a' := position_at ba true 1 1 (by decide) (by decide)
  have b' := position_at ba false 1 0 (by decide) (by decide)
  exact ⟨by decide, by simp [relativePosition, a, b, a', b']⟩

end MetaMathlibExt
