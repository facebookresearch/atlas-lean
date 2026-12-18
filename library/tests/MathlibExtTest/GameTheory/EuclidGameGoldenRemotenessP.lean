/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.EuclidGameGoldenRemoteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt

open SpragueGrundy
open scoped goldenRatio

private theorem row_two_mem : (3, 2) ∈ calkinWilfRow 2 ∧ (2, 3) ∈ calkinWilfRow 2 := by
  rw [calkinWilfRow_one_two.2]
  decide

-- Compute the two orientations' inequalities directly, without the bound under test.
example : (φ + 2) / (φ + 1) < (3 : ℝ) / 2 ∧ (3 : ℝ) / 2 < φ := by
  constructor
  · apply (div_lt_div_iff₀ (by linarith [Real.one_lt_goldenRatio]) (by norm_num)).2
    linarith [Real.one_lt_goldenRatio]
  · have h : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [Real.goldenRatio]
    linarith

example : 1 / φ < (2 : ℝ) / 3 ∧ (2 : ℝ) / 3 < (φ + 1) / (φ + 2) := by
  constructor
  · apply (div_lt_div_iff₀ Real.goldenRatio_pos (by norm_num)).2
    have h : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [Real.goldenRatio]
    linarith
  · apply (div_lt_div_iff₀ (by norm_num) (by linarith [Real.one_lt_goldenRatio])).2
    linarith [Real.one_lt_goldenRatio]

example : ((φ + 2) / (φ + 1) < (3 : ℝ) / 2 ∧ (3 : ℝ) / 2 < φ) ∨
    (1 / φ < (3 : ℝ) / 2 ∧ (3 : ℝ) / 2 < (φ + 1) / (φ + 2)) := by
  -- The hand-computed chain is (3,2) → (1,2) → (1,1).
  have remoteness_root :=
    (euclid_smithRemoteness_of_nearby_piles (m := 1) (n := 1)
      (by decide) (by decide) (by decide) (by decide)).trans (show _ = 0 by simp)

  have remoteness_one_two :=
    (euclid_smithRemoteness_of_nearby_piles (m := 1) (n := 2)
      (by decide) (by decide) (by decide) (by decide)).trans
      (show _ = 1 by rw [ite_eq_left (by decide : 1 < (2 : ℕ)), remoteness_root])

  have remoteness_three_two :=
    (euclid_smithRemoteness_of_nearby_piles (m := 3) (n := 2)
      (by decide) (by decide) (by decide) (by decide)).trans
      (show _ = 2 by
        rw [ite_eq_right (by decide : ¬ 3 < (2 : ℕ)), ite_eq_left (by decide : 2 < (3 : ℕ)),
          remoteness_one_two])
  exact golden_bounds_of_max_remoteness_P 2 3 2 row_two_mem.1 (by decide)
    euclidPPosition_small.2.2.2 remoteness_three_two

end MetaMathlibExt
