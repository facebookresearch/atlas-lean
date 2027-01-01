/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfDeltaStarShift

/-!
# Tests for moving a unit in bases three and four
-/

namespace MathlibExtTest.DeltaStarShift

open MetaMathlibExt

private def digits (i : ℕ) : ℕ := if i = 0 ∨ i = 2 then 1 else 0

private theorem blocks : IsLStarBlockSum [1, 1, 0] {(0, 1), (2, 3)} digits := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p (rfl | rfl) <;> decide
  · intro p hp q hq hne
    apply Set.disjoint_left.mpr
    intro k hk hk'
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      simp only [Set.mem_Icc] at hk hk' <;> first | exact hne rfl | omega
  · rintro p (rfl | rfl)
    · refine ⟨fun i _ hi => ?_, by decide⟩
      change i < 1 at hi
      rw [show i = 0 by omega]; decide
    · refine ⟨fun i hi hi' => ?_, by decide⟩
      change 2 ≤ i at hi
      change i < 3 at hi'
      rw [show i = 2 by omega]; decide
  · intro i hi
    have h := hi (0, 1) (by simp)
    have h' := hi (2, 3) (by simp)
    simp only [Set.mem_Icc] at h h'
    simp [digits, show i ≠ 0 by omega, show i ≠ 2 by omega]

-- Earliest possible move, at a periodic zero of the extended first block: 101 → 110.
example {Q R : ℕ → ℝ} (hQ : IsLStarFundamentalSequence [1, 1, 0] Q)
    (hR : IsLStarFundamentalSequence [2, 2, 2] R) :
    let y : ℕ → ℕ := fun i => if i < 2 then 1 else 0
    y ∈ lStarCollection [1, 1, 0] ∧
      zeckendorfDeltaStar [1, 1, 0] [2, 2, 2] Q R (zeckendorfRealEval R digits) <
        zeckendorfDeltaStar [1, 1, 0] [2, 2, 2] Q R (zeckendorfRealEval R y) := by
  have hd : digits ≠ 0 := fun h => by have := congrFun h 0; simp [digits] at this
  have hs := (zeckendorfDeltaStar_lt_shift_baseN (N := 3) le_rfl hQ hR).2 digits
    ⟨hd, _, blocks⟩ (by decide) 3 0 _ le_rfl (by decide) blocks (by simp)
  have he : digits + Pi.single (3 - 2) 1 - Pi.single (3 - 1) 1 =
      fun i : ℕ => if i < 2 then 1 else 0 := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply, digits]
    split_ifs <;> omega
  rw [he] at hs
  exact hs

example {Q R : ℕ → ℝ} (hQ : IsLStarFundamentalSequence [1, 1, 1, 0] Q)
    (hR : IsLStarFundamentalSequence [3, 3, 3, 3] R) : zeckendorfGenericExponent Q R = 1 :=
  (zeckendorfDeltaStar_lt_shift_baseN (N := 4) (by decide) hQ hR).1 le_rfl

end MathlibExtTest.DeltaStarShift
