/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Astrophysics.BinaryChirpMass
import Mathlib.Tactic.NormNum

/-! # Equal-mass and unequal-mass binaries, recovery, and detector-frame scaling -/

namespace Astrophysics.Binary

-- Equal components attain the sharp bound; unequal components do not.
example : chirpMass 3 3 = (4 : ℝ) ^ (-(3 / 5 : ℝ)) * 6 := by
  convert (chirpMass_bound (x := 3) (y := 3) (by norm_num) (by norm_num)).2.mpr rfl using 1
  norm_num

example : chirpMass 4 1 < (4 : ℝ) ^ (-(3 / 5 : ℝ)) * (4 + 1) := by
  obtain ⟨hb, he⟩ := chirpMass_bound (x := 4) (y := 1) (by norm_num) (by norm_num)
  exact lt_of_le_of_ne hb fun h => (by norm_num : (4 : ℝ) ≠ 1) (he.mp h)

-- For masses 4 and 1, the fifth power is (4 · 1)³ / (4 + 1) = 64/5.
example : chirpMass 4 1 ^ (5 : ℕ) = 64 / 5 := by
  rw [chirpMass_eq_component (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1),
    div_pow, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
  norm_num

-- A ratio of 4/25 gives sqrt(1 - 4η) = 3/5. The plus sign returns the heavier body.
example : let η : ℝ := 4 / 25
    let M := η ^ (-(3 / 5 : ℝ)) * chirpMass 4 1
    M = 5 ∧ M * (1 + Real.sqrt (1 - 4 * η)) / 2 = 4 ∧
      M * (1 - Real.sqrt (1 - 4 * η)) / 2 = 1 := by
  simpa only [show (4 : ℝ) + 1 = 5 by norm_num,
    show (4 : ℝ) * 1 / 5 ^ 2 = 4 / 25 by norm_num] using
    chirpMass_recover (x := 4) (y := 1) (by norm_num) (by norm_num) (by norm_num)

-- An equal-mass and a strictly unequal-mass binary can both have chirp mass one.
example : ∃ a x y : ℝ, 0 < a ∧ 0 < y ∧ y < x ∧ chirpMass a a = 1 ∧ chirpMass x y = 1 :=
  chirpMass_not_identifying (by norm_num)

-- Redshift 1/2 scales both components and the chirp mass by 3/2, not its reciprocal.
example : chirpMass 6 (3 / 2) = (3 / 2) * chirpMass 4 1 := by
  convert chirpMass_redshift (x := 4) (y := 1) (z := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) using 1 <;> norm_num

end Astrophysics.Binary
