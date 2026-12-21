/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiLower
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
open AnonymousPricingConstant (R)

-- Sharpness is quantified over finite feasible instances, not a bidder at infinity.
example : IsLeast {c | IsTriangularAPBound c} alaeiRho := isLeast_alaeiRho
example : ∃ (n : ℕ) (v q : Fin n → ℝ), (∀ i, 0 ≤ v i) ∧ (∀ i, 0 ≤ q i) ∧ ∑ i, q i ≤ 1 ∧
    (∀ p, 0 < p → triPriceRev v q p ≤ 1) ∧ alaeiRho - 1 / 100 ≤ ∑ i, v i * q i :=
  exists_feasible_ge (by norm_num)
example {c : ℝ} (h : c < alaeiRho) : ¬ IsTriangularAPBound c :=
  fun hc => (not_le.2 h) (alaeiRho_le_of_isTriangularAPBound hc)

/-! ### The grid at concrete parameters -/

-- With `U = 5`, `us = 2` and `m = 3` the grid is `5, 4, 3, 2`: it runs from the top price down to
-- the level price in steps of `(U - us)/m = 1`.
example : gridPoint 5 2 3 0 = 5 ∧ gridPoint 5 2 3 1 = 4 ∧ gridPoint 5 2 3 2 = 3 ∧
    gridPoint 5 2 3 3 = 2 := by
  simp only [gridPoint]; norm_num

-- Bidder `0` is the top bidder, of value `1/δ - 1` and capacity `δ`, revenue `1 - δ`; bidder `1`
-- has the first grid value below the top price.
example (ζ : ℝ) : gridValue 5 2 (1 / 10) 3 0 = 9 ∧ gridCap 5 2 (1 / 10) ζ 3 0 = 1 / 10 ∧
    gridValue 5 2 (1 / 10) 3 1 = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [gridValue, Fin.cons_zero]; norm_num
  · simp only [gridCap, Fin.cons_zero]
  · simp only [gridValue, gridPoint]
    rw [show (1 : Fin (3 + 1)) = Fin.succ 0 from rfl, Fin.cons_succ]
    norm_num

-- The boundary `δ = 1/(U + 1)` of `GridParams` puts the top value exactly at `U`.
example : (1 : ℝ) / (1 / (5 + 1)) - 1 = 5 := by norm_num

-- With no grid steps the mesh `(U - us)/0` is `0` in Lean and every point is `U`; `GridParams`
-- excludes `m = 0`.
example : gridPoint 5 2 0 7 = 5 := by simp [gridPoint]
example {U us δ ζ : ℝ} : ¬ GridParams U us δ ζ 0 := fun H => lt_irrefl 0 H.m_pos

/-! ### One base increment and the scaling of a grid capacity

These evaluate the definitions at bare numbers; no claim is made that the numbers satisfy
`GridParams`. -/

-- The first base increment of the grid `5, 4, 3, 2` is `exp (R 4 - R 5) - 1`.
example : gridBase 5 2 3 0 = Real.exp (R 4 - R 5) - 1 := by
  simp only [gridBase, gridPoint]; norm_num

-- With `ζ = 1/4`, `θ = (1 - 2ζ)² = 1/4`, and the value of bidder `1` is `4`, so its capacity is
-- the base increment divided by `16`.
example (δ : ℝ) : gridCap 5 2 δ (1 / 4) 3 1 = (Real.exp (R 4 - R 5) - 1) / 16 := by
  rw [show (1 : Fin (3 + 1)) = Fin.succ 0 from rfl]
  simp only [gridCap, Fin.cons_succ, gridBase, gridPoint]
  norm_num
  ring

/-! ### Totalized division by zero -/

-- At `δ = 0` the top value is `1/0 - 1 = -1`.
example : gridValue 5 2 0 3 0 = -1 := by simp [gridValue]

-- At `U = 5`, `us = 0`, `m = 1` the grid value of bidder `1` is `0`, and its capacity is `0`.
example (δ ζ : ℝ) : gridValue 5 0 δ 1 1 = 0 ∧ gridCap 5 0 δ ζ 1 1 = 0 := by
  rw [show (1 : Fin (1 + 1)) = Fin.succ 0 from rfl]
  simp [gridValue, gridCap, gridPoint]

-- The log rearrangement is only for `p > 1`; its totalized expression at `1` is zero.
example : Real.log ((1 : ℝ) / (1 - 1)) = 0 := by simp

-- An endpoint above `U` alone need not give a negative base: a zero-step mesh is constant.
example : gridBase 2 3 0 0 = 0 := by simp [gridBase, gridPoint]

/-! ### Outside the standing conditions -/

-- An ascending grid, `us = 3 > U = 2`: the base increment is negative, and `GridParams` fails.
example : gridBase 2 3 1 0 < 0 := by
  have h : R 3 < R 2 :=
    AnonymousPricingConstant.strictAntiOn_R (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (1 : ℝ) < 3) (by norm_num)
  have e : gridBase 2 3 1 0 = Real.exp (R 3 - R 2) - 1 := by
    simp only [gridBase, gridPoint]; norm_num
  rw [e, sub_neg]
  exact Real.exp_lt_one_iff.2 (by linarith)
example {δ ζ : ℝ} : ¬ GridParams 2 3 δ ζ 1 := fun H => by linarith [H.us_lt_U]

-- Past the last index the points continue below `us`: `gridPoint 5 2 3 4 = 1`.
example : gridPoint 5 2 3 4 = 1 := by simp only [gridPoint]; norm_num

-- The grid order is weak: equal indices give equal points.
example {U us δ ζ : ℝ} {m : ℕ} (H : GridParams U us δ ζ m) (k : ℕ) :
    gridPoint U us m k ≤ gridPoint U us m k := (H.point_lt_iff).2 le_rfl

-- Under the standing conditions the instance is feasible for (P3) and its objective is at least
-- `1 - δ + (1 - 2ζ)² (V us - V U)`.
example {U us δ ζ : ℝ} {m : ℕ} (H : GridParams U us δ ζ m) :
    (∀ p, 0 < p → triPriceRev (gridValue U us δ m) (gridCap U us δ ζ m) p ≤ 1) ∧
      ∑ i, gridCap U us δ ζ m i ≤ 1 ∧
      1 - δ + (1 - 2 * ζ) ^ 2 * (R us - R U) ≤
        ∑ i, gridValue U us δ m i * gridCap U us δ ζ m i :=
  ⟨H.feasible, H.capacity, H.revenue⟩
