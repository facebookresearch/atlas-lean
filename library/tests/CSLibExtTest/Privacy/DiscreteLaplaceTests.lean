/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Privacy.DiscreteLaplace
import Mathlib.Tactic.NormNum

/-!
# Tests for the discrete Laplace distribution

At decay `1/2`, the center and the two nearest neighbors have masses `1/3`
and `1/6`, respectively (Ghosh, Roughgarden, and Sundararajan, 2012,
Figure 1(a)). The tests also check the next power, translation by `3`,
and the zero-decay point mass, using only public interfaces.
-/

open Cslib.Crypto.Privacy CSLibExt.Privacy.DiscreteMechanisms
open scoped ENNReal

private theorem half_lt_one : ENNReal.ofReal (1 / 2) < 1 :=
  ENNReal.ofReal_lt_one.mpr (by norm_num)

private theorem half_coefficient :
    (1 - ENNReal.ofReal (1 / 2)) / (1 + ENNReal.ofReal (1 / 2)) = ENNReal.ofReal (1 / 3) := by
  rw [← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 2)]
  norm_num

private theorem half_center :
    twoSidedGeometric (ENNReal.ofReal (1 / 2)) half_lt_one 0 = ENNReal.ofReal (1 / 3) := by
  simp only [twoSidedGeometric_apply, half_coefficient, Int.natAbs_zero, pow_zero, mul_one]

private theorem half_neighbor (z : ℤ) (hz : z.natAbs = 1) :
    twoSidedGeometric (ENNReal.ofReal (1 / 2)) half_lt_one z = ENNReal.ofReal (1 / 6) := by
  rw [twoSidedGeometric_apply, half_coefficient, hz, pow_one,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  norm_num

example :
    twoSidedGeometric (ENNReal.ofReal (1 / 2)) half_lt_one 0 = ENNReal.ofReal (1 / 3) ∧
    twoSidedGeometric (ENNReal.ofReal (1 / 2)) half_lt_one 1 = ENNReal.ofReal (1 / 6) ∧
    twoSidedGeometric (ENNReal.ofReal (1 / 2)) half_lt_one (-1) = ENNReal.ofReal (1 / 6) ∧
    twoSidedGeometric (ENNReal.ofReal (1 / 2)) half_lt_one (-2) = ENNReal.ofReal (1 / 12) := by
  refine ⟨half_center, half_neighbor 1 rfl, half_neighbor (-1) rfl, ?_⟩
  rw [twoSidedGeometric_apply, half_coefficient, show (-2 : ℤ).natAbs = 2 from rfl,
    ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  norm_num

example :
    twoSidedGeometric 0 zero_lt_one 0 = 1 ∧
    twoSidedGeometric 0 zero_lt_one (-1) = 0 ∧
    twoSidedGeometric 0 zero_lt_one 1 = 0 := by
  norm_num [twoSidedGeometric_apply, show (-1 : ℤ).natAbs = 1 from rfl]

example : ((twoSidedGeometric 0 zero_lt_one).map (fun z ↦ 3 + z)) = PMF.pure 3 := by
  rw [twoSidedGeometric_zero, PMF.pure_map, add_zero]

example :
    ((twoSidedGeometric (ENNReal.ofReal (1 / 2)) half_lt_one).map (fun z ↦ 3 + z)) 3 =
      ENNReal.ofReal (1 / 3) ∧
    ((twoSidedGeometric (ENNReal.ofReal (1 / 2)) half_lt_one).map (fun z ↦ 3 + z)) 2 =
      ENNReal.ofReal (1 / 6) ∧
    ((twoSidedGeometric (ENNReal.ofReal (1 / 2)) half_lt_one).map (fun z ↦ 3 + z)) 4 =
      ENNReal.ofReal (1 / 6) := by
  classical
  have shift (y : ℤ) :
      ((twoSidedGeometric (ENNReal.ofReal (1 / 2)) half_lt_one).map (fun z ↦ 3 + z)) y =
        twoSidedGeometric (ENNReal.ofReal (1 / 2)) half_lt_one (y - 3) := by
    rw [PMF.map_apply, tsum_eq_single (y - 3)]
    · rw [ite_eq_left (by omega)]
    · intro z hz
      exact ite_eq_right (by omega)
  simp only [shift, show (3 : ℤ) - 3 = 0 by decide, show (2 : ℤ) - 3 = -1 by decide,
    show (4 : ℤ) - 3 = 1 by decide]
  exact ⟨half_center, half_neighbor (-1) rfl, half_neighbor 1 rfl⟩

-- Scale `1 / log 2` has decay `1 / 2`. Apply the compatibility theorem to
-- the query `x ↦ x + 2` at input `1` and check the mass one step to its left.
example :
    geomMech (fun x : ℤ ↦ x + 2) (1 / (1 / Real.log 2))
      (one_div_pos.mpr (one_div_pos.mpr (Real.log_pos (by norm_num)))) 1 2 =
        ENNReal.ofReal (1 / 6) := by
  have hα : ENNReal.ofReal (Real.exp (-(1 / (1 / Real.log 2)))) = ENNReal.ofReal (1 / 2) := by
    rw [one_div_one_div, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  classical
  rw [← twoSidedGeometric_map_eq_geomMech, PMF.map_apply, tsum_eq_single (-1)]
  · rw [ite_eq_left (by decide), twoSidedGeometric_apply, hα, half_coefficient,
      show (-1 : ℤ).natAbs = 1 from rfl, pow_one,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    norm_num
  · intro z hz
    exact ite_eq_right (by omega)
