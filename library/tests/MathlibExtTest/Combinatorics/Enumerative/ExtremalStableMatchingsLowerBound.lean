/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ExtremalStableMatchingsLowerBound

/-! Boundary and worked examples for the crossed-block lower bound: the bound is exact for
`n = 0, 1, 2`, the `n = 3` block profile is the crossed `2 × 2` market plus a mutually top
leftover pair, crossing is what makes both block matchings stable, and the cyclic `3 × 3`
profile beats the bound. -/

namespace ExtremalStableMatchingsLowerBoundTest
open MetaMathlibExt.StableMatchingSequences

/-! ### Boundaries `n = 0, 1, 2`: the bound equals the maximum. -/

example : maxStableMatchingCount 0 = 2 ^ (0 / 2) :=
  le_antisymm (Finset.sup_le fun P _ => stableMatchingCount_le_factorial P)
    (two_pow_half_le_maxStableMatchingCount 0)

example : maxStableMatchingCount 1 = 2 ^ (1 / 2) := maxStableMatchingCount_one

example : maxStableMatchingCount 2 = 2 ^ (2 / 2) := maxStableMatchingCount_two

/-! ### `n = 3`: the block profile. -/

/-- Partners on `Fin 3`: `0 ↔ 1` and the leftover agent `2` is its own partner. -/
example : (blockPartner (0 : Fin 3), blockPartner (1 : Fin 3), blockPartner (2 : Fin 3)) =
    (1, 0, 2) := by decide

/-- The block `{0, 1}` is the crossed `2 × 2` market; `2` and `2` are mutual first choices. -/
example :
    let P := crossedBlockProfile 3
    manRank P 0 0 = 0 ∧ manRank P 0 1 = 1 ∧ manRank P 1 1 = 0 ∧ manRank P 1 0 = 1 ∧
      womanRank P 0 1 = 0 ∧ womanRank P 0 0 = 1 ∧ womanRank P 1 0 = 0 ∧
      womanRank P 1 1 = 1 ∧ manRank P 2 2 = 0 ∧ womanRank P 2 2 = 0 := by
  decide +kernel

/-- Both block matchings: keep `{0, 1}` straight or cross it; `2` stays with `2`. -/
example : (blockSwap (n := 3) fun _ => false) = Equiv.refl _ ∧
    (blockSwap (n := 3) fun _ => true) = Equiv.swap 0 1 := by
  decide +kernel

example : 2 ≤ stableMatchingCount (crossedBlockProfile 3) :=
  two_pow_half_le_stableMatchingCount_crossedBlockProfile 3

/-- Negative: a matching that pairs across blocks is blocked (man 1 and woman 1). -/
example : ¬ IsStableMatching (crossedBlockProfile 3) (Equiv.swap 1 2) := by
  rw [isStableMatching_iff]
  decide +kernel

/-- Negative: without crossing (each woman also ranks her own index first), crossing a block
is blocked, so the women's crossed rankings are needed. -/
example : ¬ IsStableMatching
    ((fun i => topTwo i (blockPartner i), fun j => topTwo j (blockPartner j)) :
      PreferenceProfile 2) (blockSwap fun _ => true) := by
  rw [isStableMatching_iff]
  decide +kernel

/-! ### `n = 3`: the cyclic profile beats `2 ^ (3 / 2) = 2`. -/

example : 3 ≤ maxStableMatchingCount 3 ∧ maxStableMatchingCount 3 ≤ 6 :=
  ⟨three_le_stableMatchingCount_cyclicProfileThree.trans
      (stableMatchingCount_le_maxStableMatchingCount _),
    Finset.sup_le fun P _ => stableMatchingCount_le_factorial P⟩

example : 2 ^ (3 / 2) < maxStableMatchingCount 3 := two_pow_half_lt_maxStableMatchingCount_three

/-- Negative: the cyclic profile has an unstable matching (the transposition of `0` and `1`). -/
example : ¬ IsStableMatching cyclicProfileThree (Equiv.swap 0 1) := by
  rw [isStableMatching_iff]
  decide +kernel

end ExtremalStableMatchingsLowerBoundTest
