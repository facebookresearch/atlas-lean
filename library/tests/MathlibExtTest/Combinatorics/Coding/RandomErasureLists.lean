/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.Coding.RandomErasureLists

/-! # Fixed-size ternary codes under one erasure -/

namespace MathlibExtTest.Combinatorics.Coding.RandomErasureLists

open MathlibExt.Combinatorics.Coding.RandomErasureLists Finset

-- Of the 84 three-point subsets of a 3-by-3 grid, precisely the three complete rows and the
-- three complete columns violate list limit two when a single coordinate is visible.
example : (badCodes (Fin 3) 2 3 1 2).card = 6 ∧ (9 : ℕ).choose 3 = 84 := by decide +kernel

-- The uniform bad fraction 6/84 satisfies the finite bound 2/9. The good code guaranteed by
-- the theorem has exactly three distinct words, not just three possibly repeated labels.
example : ((badCodes (Fin 3) 2 3 1 2).card : ℝ) / 84 ≤ 2 / 9 := by
  have h := bad_fraction_le (Fin 3) (n := 2) (M := 3) (s := 1) (L := 2) (by decide)
    (by decide) (by decide)
  norm_num [Nat.choose] at h ⊢
  exact h

example : ∃ C : Finset (Fin 2 → Fin 3), C.card = 3 ∧ ∀ T : Finset (Fin 2), T.card = 1 →
    ∀ y : T → Fin 3, (fiber C T y).card ≤ 2 :=
  exists_erasure_code (Fin 3) (by decide) (by decide) (by decide)

-- At full rate one erased ternary symbol forces a list of size at least three, for either
-- choice of the visible coordinate, by the converse.
example (T : Finset (Fin 2)) (hT : T.card = 1) : ∃ y : T → Fin 3, 3 ≤ (fiber univ T y).card := by
  apply pow_le_fiber (A := Fin 3) univ T 1
  simp [hT]

end MathlibExtTest.Combinatorics.Coding.RandomErasureLists
