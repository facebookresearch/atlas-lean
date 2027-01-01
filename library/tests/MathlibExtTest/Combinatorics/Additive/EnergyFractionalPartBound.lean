/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.EnergyFractionalPartBound
import Mathlib.Tactic.NormNum

/-!
# Tests for the fractional-part bound on normalized additive energy

The set `{0, 1}` in `ℤ/5ℤ` has energy `6` and density `2/5`, and `5/2` has fractional part `1/2`.
Its normalized energy `6/125 = 30/625` lies below `(2/5)³ - (2/5)⁴ · 1/2 · 1/2 = 36/625`, which is
smaller than the cube `(2/5)³ = 40/625` of the density.
-/

namespace MathlibExtTest.Combinatorics.Additive.EnergyFractionalPartBound

/-- The set `{0, 1}` in `ℤ/5ℤ` has six additive quadruples. -/
private theorem energy_pair : ({0, 1} : Finset (ZMod 5)).addEnergy {0, 1} = 6 := by decide

/-- At density `2/5` the reciprocal `5/2` has fractional part `1/2`, so the bound is `36/625`. -/
example : (({0, 1} : Finset (ZMod 5)).addEnergy {0, 1} : ℝ) / 5 ^ 3 ≤ 36 / 625 := by
  have h := Finset.addEnergy_div_card_pow_three_le_and_sharp.1
    (A := ({0, 1} : Finset (ZMod 5))) (by simp)
  have hd : (({0, 1} : Finset (ZMod 5)).dens : ℝ) = 2 / 5 := by
    rw [Finset.nnratCast_dens, ZMod.card, show ({0, 1} : Finset (ZMod 5)).card = 2 by decide]
    norm_num
  have hf : Int.fract (1 / (2 / 5 : ℝ)) = 1 / 2 := by
    rw [Int.fract, show ⌊(1 / (2 / 5 : ℝ))⌋ = 2 by norm_num [Int.floor_eq_iff]]
    norm_num
  rw [hd, hf, ZMod.card] at h
  norm_num at h ⊢
  exact h

/-- The normalized energy `6/125` of the pair is strictly below the bound `36/625`. -/
example : (({0, 1} : Finset (ZMod 5)).addEnergy {0, 1} : ℝ) / 5 ^ 3 < 36 / 625 := by
  rw [energy_pair]
  norm_num

/-- In the trivial group `ℤ/1ℤ` the singleton has density `1` and normalized energy `1`. -/
example : (({0} : Finset (ZMod 1)).dens : ℝ) = 1 ∧
    (({0} : Finset (ZMod 1)).addEnergy {0} : ℝ) / (Fintype.card (ZMod 1) : ℝ) ^ 3 = 1 := by
  obtain ⟨hd, hE, -⟩ := Finset.addEnergy_div_card_pow_three_le_and_sharp.{0}.2 1
  exact ⟨hd.trans (by norm_num), hE.trans (by norm_num)⟩

/-- In `ℤ/4ℤ` the singleton attains the bound, and both sides equal `1/64`. -/
example : (({0} : Finset (ZMod 4)).dens : ℝ) ^ 3 - (({0} : Finset (ZMod 4)).dens : ℝ) ^ 4 *
    Int.fract (1 / (({0} : Finset (ZMod 4)).dens : ℝ)) *
      (1 - Int.fract (1 / (({0} : Finset (ZMod 4)).dens : ℝ))) = 1 / 64 := by
  obtain ⟨-, hE, h⟩ := Finset.addEnergy_div_card_pow_three_le_and_sharp.{0}.2 4
  exact (h.symm.trans hE).trans (by norm_num)

end MathlibExtTest.Combinatorics.Additive.EnergyFractionalPartBound
