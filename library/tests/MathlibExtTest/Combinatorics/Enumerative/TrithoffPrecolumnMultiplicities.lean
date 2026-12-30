/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TrithoffPrecolumnMultiplicities

/-!
# Distinguishing the wall, seed and pre-seed

The Tribonacci word begins $abac$. The wall therefore skips position four; value two
has different multiplicities in the seed and pre-seed because its letter is $b$. Value
four illustrates the $c$ case, and zero has no preceding letter at all. These conclusions
hold for every choice of valid first-column numerals, including padded ones.
-/

namespace MathlibExtTest.TrithoffPrecolumnMultiplicities

open MetaMathlibExt InfiniteWord

private noncomputable abbrev first (i : ℕ) := Nat.nth (fun m => 0 < m ∧ ∃ w,
  IsTribonacciRepr w m ∧ w.getD 0 0 = 1) i

example (R : ℕ → List ℕ) (hr : ∀ i, IsTribonacciRepr (R i) (first i)) :
    let second (i : ℕ) : ℤ := tribonacciValue (0 :: R i)
    let third (i : ℕ) : ℤ := tribonacciValue (0 :: 0 :: R i)
    let wall (i : ℕ) := third i - second i - first i
    let seed (i : ℕ) := second i - first i - wall i
    let pre (i : ℕ) := (first i : ℤ) - wall i - seed i
    wall 2 = 3 ∧ wall 3 = 5 ∧ {i | seed i = 0}.ncard = 1 ∧ {i | pre i = 0}.ncard = 2 ∧
      {i | seed i = 2}.ncard = 1 ∧ {i | pre i = 2}.ncard = 3 ∧
      {i | seed i = 4}.ncard = 1 ∧ {i | pre i = 4}.ncard = 2 := by
  dsimp only
  obtain ⟨hw, ⟨_, _, hs⟩, _, _, hp⟩ := trithoff_wall_seed_preseed R hr
  let P (n : ℕ) := tribonacciWord n ≠ .c
  have pos₂ : Nat.nth P 2 = 2 := by
    simpa only [show Nat.count P 2 = 2 by decide] using Nat.nth_count (show P 2 by decide)
  have pos₃ : Nat.nth P 3 = 4 := by
    simpa only [show Nat.count P 4 = 3 by decide] using Nat.nth_count (show P 4 by decide)
  refine ⟨(hw 2).trans ?_, (hw 3).trans ?_, (hs 0).trans ?_, (hp 0).trans ?_,
    (hs 2).trans ?_, (hp 2).trans ?_, (hs 4).trans ?_, (hp 4).trans ?_⟩
  · change 1 + (Nat.nth P 2 : ℤ) = 3; rw [pos₂]; decide
  · change 1 + (Nat.nth P 3 : ℤ) = 5; rw [pos₃]; decide
  all_goals decide

end MathlibExtTest.TrithoffPrecolumnMultiplicities
