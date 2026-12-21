/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PhyslibExt.Chemistry.IonicStrength

/-! # Tests for ionic strength -/

namespace Chemistry.SolutionComposition

-- The two ions of a single strong electrolyte have molalities proportional to its molality.
example (n : Fin 2 → ℝ) (z : Fin 2 → ℤ) (mSolvent V m : ℝ) (νp νm : ℕ)
    (hp : molality (n 0) mSolvent = νp * m) (hm : molality (n 1) mSolvent = νm * m) :
    (ionicStrength n z mSolvent V).1 =
      1 / 2 * m * ((νp : ℝ) * (z 0 : ℝ) ^ 2 + (νm : ℝ) * (z 1 : ℝ) ^ 2) := by
  simp only [ionicStrength, Fin.sum_univ_two, hp, hm]
  ring

-- Unit charges give the electrolyte molality on the molality basis.
example (m : ℝ) : (ionicStrength (fun _ : Fin 2 ↦ m) ![1, -1] 1 1).1 = m := by
  norm_num [ionicStrength, molality, Fin.sum_univ_two]
  ring

-- Divalent ions give four times the electrolyte molality; the neutral solute contributes zero.
-- The two bases differ because the solvent mass and solution volume differ.
example : ionicStrength (![12, 12, 19] : Fin 3 → ℝ) ![2, -2, 0] 4 6 = (12, 8) := by
  norm_num [ionicStrength, molality, molarity, Fin.sum_univ_succ]

example (n : Fin 0 → ℝ) (z : Fin 0 → ℤ) (mSolvent V : ℝ) :
    ionicStrength n z mSolvent V = (0, 0) := by
  simp [ionicStrength]

end Chemistry.SolutionComposition
