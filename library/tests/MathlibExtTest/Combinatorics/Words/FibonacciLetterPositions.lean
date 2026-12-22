/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.InfiniteWord.FibonacciWordPrefix
import MathlibExt.Combinatorics.Words.BinaryWordDeletion
import MathlibExt.Combinatorics.Words.FibonacciDeletion
import MathlibExt.Combinatorics.Words.FibonacciLetterPositions

open MetaMathlibExt

private def initial : List Bool := [false, true, false, false, true, false, true, false]

private theorem initial_letter (i : ℕ) (hi : i < 8) : fibInf i = initial.getD i false := by
  have hp : i < (fibWord 4).length := by rw [fibWord_four]; exact hi
  simpa only [fibWord_four, initial] using (fibInf_agrees 4 i hp).symm

private theorem nth_at (b : Bool) (n p : ℕ) (hp : p < 8) (hb : initial.getD p false = b)
    (hn : Nat.count (fun i => initial.getD i false = b) p = n) :
    Nat.nth (fun i => fibInf i = b) n = p := by
  have hc : Nat.count (fun i => fibInf i = b) p = Nat.count (fun i => initial.getD i false = b) p :=
    le_antisymm
      (Nat.count_mono_left fun i hi h => by simpa only [initial_letter i (hi.trans hp)] using h)
      (Nat.count_mono_left fun i hi h => by simpa only [initial_letter i (hi.trans hp)] using h)
  rw [← hn, ← hc]
  exact Nat.nth_count (p := fun i => fibInf i = b) ((initial_letter p hp).trans hb)

-- Read both gaps after the first and second occurrences directly from `abaababa`.
-- The coding letter is `a` for the first gap and `b` for the second gap.
example :
    let pa := Nat.nth (fun i => fibInf i = false)
    let pb := Nat.nth (fun i => fibInf i = true)
    pa 1 - pa 0 = 2 ∧ pa 2 - pa 1 = 1 ∧ pb 1 - pb 0 = 3 ∧ pb 2 - pb 1 = 2 ∧
      (pb 1 : ℤ) - pa 1 = 2 := by
  dsimp only
  rw [nth_at false 0 0 (by decide) (by decide) (by decide),
    nth_at false 1 2 (by decide) (by decide) (by decide),
    nth_at false 2 3 (by decide) (by decide) (by decide),
    nth_at true 0 1 (by decide) (by decide) (by decide),
    nth_at true 1 4 (by decide) (by decide) (by decide),
    nth_at true 2 6 (by decide) (by decide) (by decide)]
  decide

-- Check the signed relative position at the one-based boundary independently.
example : relativePosition (fun i => !fibInf i) 1 = 1 := by
  apply relativePosition_one_of_head_ab
  · rw [initial_letter 0 (by decide)]
    decide
  · rw [initial_letter 1 (by decide)]
    decide

-- Client check: the public theorem gives all three values at the second occurrence.
example :
    let f := fun i => !fibInf i
    letterPosition f true 3 - letterPosition f true 2 = 1 ∧
      letterPosition f false 3 - letterPosition f false 2 = 2 ∧ relativePosition f 2 = 2 := by
  have h₁ : fibInf 1 = true := (initial_letter 1 (by decide)).trans (by decide)
  obtain ⟨ha, hb, hr⟩ := fibonacciWord_letterPosition_diff
  refine ⟨?_, ?_, hr 2 (by decide)⟩
  · simpa [h₁] using ha 2 (by decide)
  · simpa [h₁] using hb 2 (by decide)

private theorem deleted_initial_letter (i : ℕ) (hi : i < 6) :
    deletion (fun j => !fibInf j) i = !(initial.getD (i + 2) false) := by
  have h₀ : (!fibInf 0) = true := by rw [initial_letter 0 (by decide)]; decide
  have h₁ : (!fibInf 1) = false := by rw [initial_letter 1 (by decide)]; decide
  rw [deletion_of_head_ab h₀ h₁]
  exact congrArg Bool.not (initial_letter (i + 2) (by omega))

private theorem deleted_nth_at (α : Bool) (k p : ℕ) (hp : p < 6)
    (hletter : (!initial.getD (p + 2) false) = α)
    (hcount : Nat.count (fun i => (!initial.getD (i + 2) false) = α) p = k) :
    Nat.nth (fun i => deletion (fun j => !fibInf j) i = α) k = p := by
  have hc : Nat.count (fun i => deletion (fun j => !fibInf j) i = α) p =
      Nat.count (fun i => (!initial.getD (i + 2) false) = α) p :=
    le_antisymm
      (Nat.count_mono_left fun i hi h => by simpa only [deleted_initial_letter i (hi.trans hp)] using h)
      (Nat.count_mono_left fun i hi h => by simpa only [deleted_initial_letter i (hi.trans hp)] using h)
  rw [← hcount, ← hc]
  exact Nat.nth_count ((deleted_initial_letter p hp).trans hletter)

-- The public API has no general lemma relating the relative position of a word to
-- its `Nat.nth` ranks. Only this bridge unfolds the two definitions; the prefix
-- computations use `Nat.count` and `Nat.nth_count` with the word kept opaque.
private theorem relativePosition_of_nth_at {w : ℕ → Bool} (n a b : ℕ)
    (ha : Nat.nth (fun i => w i = true) (n - 1) = a)
    (hb : Nat.nth (fun i => w i = false) (n - 1) = b) :
    relativePosition w n = (b : ℤ) - a := by
  simp only [relativePosition, letterPosition, ha, hb]

-- The suffix starts `aababa`: the first two `a` positions are 0 and 1, and the
-- first two `b` positions are 2 and 4. Compute the integer differences separately.
example : relativePosition (deletion (fun i => !fibInf i)) 1 = (1 : ℤ) + 1 := by
  rw [relativePosition_of_nth_at 1 0 2
    (deleted_nth_at true 0 0 (by decide) (by decide) (by decide))
    (deleted_nth_at false 0 2 (by decide) (by decide) (by decide))]
  decide

example : relativePosition (deletion (fun i => !fibInf i)) 2 = (2 : ℤ) + 1 := by
  rw [relativePosition_of_nth_at 2 1 4
    (deleted_nth_at true 1 1 (by decide) (by decide) (by decide))
    (deleted_nth_at false 1 4 (by decide) (by decide) (by decide))]
  decide

-- Client check at another occurrence.
example : relativePosition (deletion (fun i => !fibInf i)) 3 = 4 :=
  relativePosition_deletion_fibonacciWord 3 (by decide)
