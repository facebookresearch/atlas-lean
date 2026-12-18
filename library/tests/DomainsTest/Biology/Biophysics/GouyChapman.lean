/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.GouyChapman
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Checks for the Gouy–Chapman profile and both charged branches

With `e = ε = k_B = T = 1` and `C₀ = 1/2`, the charge `σ = -3/2` gives reduced charge `-3/2` and
charge ratio `-4/3`, and the charge `σ = 3/2` gives reduced charge `3/2` and charge ratio `4/3`.
The two radicals in the branch formulas are rational in these examples, so the printed and
corrected formulas can be compared by exact arithmetic.
-/

open Set WantedExt.Biology.Biophysics.GouyChapmanWanted

/-- Even at `e = 0`, the parameter computed from zero charge gives the zero function. -/
example (ε kB T C₀ : ℝ) :
    let h := reducedCharge 0 ε kB T C₀ 0
    gcProfile (h / (2 + Real.sqrt (4 + h ^ 2))) = 0 := by
  obtain ⟨_, hg, hΦ⟩ := profile_eq_zero_of_uncharged 0 ε kB T C₀
  dsimp only
  rw [hg]
  exact funext hΦ

/-- At the surface with `g = 1/2`, the logarithm has argument `3`. -/
example : gcProfile (1 / 2) 0 = 2 * Real.log 3 := by
  norm_num [gcProfile]

local notation "h₀" => reducedCharge 1 1 1 1 (1 / 2) (-3 / 2)
local notation "a₀" => chargeRatio 1 1 1 1 (1 / 2) (-3 / 2)

/-- **Independent check at a negative charge.** The printed expression exceeds `1`; the
corrected expression agrees with the reduced-charge formula and belongs to `(-1, 0)`. -/
example : 1 < -a₀ + Real.sqrt (1 + a₀ ^ 2) ∧
    h₀ / (2 + Real.sqrt (4 + h₀ ^ 2)) = -a₀ - Real.sqrt (1 + a₀ ^ 2) ∧
    -a₀ - Real.sqrt (1 + a₀ ^ 2) ∈ Ioo (-1) 0 := by
  have hh : h₀ = -3 / 2 := by
    rw [reducedCharge_eq_div_sqrt 1 1 1 1 (1 / 2) (-3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have ha : a₀ = -4 / 3 := by
    have hha := reducedCharge_mul_chargeRatio 1 1 1 1 (1 / 2) (-3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [hh] at hha
    calc
      a₀ = 2 / (-3 / 2) := (eq_div_iff_mul_eq (by norm_num)).2 ((mul_comm _ _).trans hha)
      _ = -4 / 3 := by norm_num
  rw [hh, ha]
  norm_num [mem_Ioo]

/-- **Client check.** Apply the public theorem to locate the corrected branch at this charge. -/
example : -a₀ - Real.sqrt (1 + a₀ ^ 2) ∈ Ioo (-1) 0 :=
  (g_eq_corrected_of_neg 1 1 1 1 (1 / 2) (-3 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2

local notation "h₁" => reducedCharge 1 1 1 1 (1 / 2) (3 / 2)
local notation "a₁" => chargeRatio 1 1 1 1 (1 / 2) (3 / 2)

/-- **Independent check at a positive charge.** The printed expression agrees with the
reduced-charge formula and equals `1/3`, which belongs to `(0, 1)`. -/
example : h₁ / (2 + Real.sqrt (4 + h₁ ^ 2)) = -a₁ + Real.sqrt (1 + a₁ ^ 2) ∧
    -a₁ + Real.sqrt (1 + a₁ ^ 2) = 1 / 3 ∧ -a₁ + Real.sqrt (1 + a₁ ^ 2) ∈ Ioo 0 1 := by
  have hh : h₁ = 3 / 2 := by
    rw [reducedCharge_eq_div_sqrt 1 1 1 1 (1 / 2) (3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have ha : a₁ = 4 / 3 := by
    have hha := reducedCharge_mul_chargeRatio 1 1 1 1 (1 / 2) (3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [hh] at hha
    calc
      a₁ = 2 / (3 / 2) := (eq_div_iff_mul_eq (by norm_num)).2 ((mul_comm _ _).trans hha)
      _ = 4 / 3 := by norm_num
  rw [hh, ha]
  norm_num [mem_Ioo]

/-- **Client check.** Apply the public theorem to locate the printed branch at this charge. -/
example : -a₁ + Real.sqrt (1 + a₁ ^ 2) ∈ Ioo 0 1 :=
  (g_eq_printed_of_pos 1 1 1 1 (1 / 2) (3 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
