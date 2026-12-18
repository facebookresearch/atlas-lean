/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.CircuitArrayXColumnRecursion
import MathlibExt.NumberTheory.Recurrences.CircuitArrayXSmallEntries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MetaMathlibExt

local notation "x" => (RatFunc.X : RatFunc ℚ)

-- The initial value, calculated independently of the column recursion.
example : circuitArrayX 0 1 = (x - 3) / x := circuitArrayX_zero_one

-- The diagonal left edge in column 2: both input triangles have edges ((X - 3)/X, 1, 1).
example :
    let t : CircuitEdge → RatFunc ℚ := fun
      | .left => circuitArrayX 0 1
      | .right | .base => 1
    circuitArrayX 2 2 = circuitPerimeter t t := by
  dsimp only
  rw [circuitArrayX_small_entries.1, circuitArrayX_zero_one,
    (circuitReduction_of_right_eq_base _ (fun _ => 1) rfl rfl).1]
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  have h₁ : x - 1 ≠ 0 := by
    simpa using RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (1 : ℚ))
  have hd : 3 * x - 3 ≠ 0 := by
    rw [show 3 * x - 3 = 3 * (x - 1) by ring]
    exact mul_ne_zero (by norm_num) h₁
  simp only [mul_one]
  rw [show (x - 3) / x + 1 + 1 = (3 * x - 3) / x by field_simp; ring]
  field_simp

-- The right edge in column 2: the last two input triangles come from negative rows.
example :
    let t : CircuitEdge → RatFunc ℚ := fun
      | .left => circuitArrayX 0 1
      | .right | .base => 1
    circuitArrayX 1 2 = circuitRightEdge t (fun _ => 1) (fun _ => 1) := by
  dsimp only
  rw [circuitArrayX_small_entries.2.2, circuitArrayX_zero_one,
    (circuitReduction_of_right_eq_base _ _ rfl rfl).2.2]
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  have h₁ : x - 1 ≠ 0 := by
    simpa using RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (1 : ℚ))
  have hd : 3 * x - 3 ≠ 0 := by
    rw [show 3 * x - 3 = 3 * (x - 1) by ring]
    exact mul_ne_zero (by norm_num) h₁
  simp only [mul_one]
  rw [show (x - 3) / x + 1 + 1 = (3 * x - 3) / x by field_simp; ring]
  norm_num
  field_simp
  ring

-- The interior left edge in column 3: both preceding-column triangles have nontrivial left edges.
example :
    let t : CircuitEdge → RatFunc ℚ := fun
      | .left => circuitArrayX 2 2
      | .right | .base => circuitArrayX 1 2
    let u : CircuitEdge → RatFunc ℚ := fun
      | .left => circuitArrayX 0 2
      | .right | .base => 1
    circuitArrayX 2 3 = circuitLeftEdge t u u := by
  dsimp only
  have hf : circuitArrayX 0 2 = (3 * x - 1) / (3 * x) := by
    rw [(circuitArrayX_row_zero 2 (by norm_num)).1]
    norm_num
  rw [circuitArrayX_small_entries.2.1,
    (circuitReduction_of_right_eq_base _ _ rfl rfl).2.1,
    circuitArrayX_small_entries.1, circuitArrayX_small_entries.2.2, hf]
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  have h₁ : x - 1 ≠ 0 := by
    simpa using RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (1 : ℚ))
  have h₃ : 3 * x - 1 ≠ 0 := by
    rw [show 3 * x - 1 = 3 * (x - 1 / 3) by ring]
    refine mul_ne_zero (by norm_num) ?_
    simpa using RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (1 / 3 : ℚ))
  have h₉ : 9 * x - 1 ≠ 0 := by
    rw [show 9 * x - 1 = 9 * (x - 1 / 9) by ring]
    refine mul_ne_zero (by norm_num) ?_
    simpa using RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (1 / 9 : ℚ))
  have hd : 3 * x - 3 ≠ 0 := by
    rw [show 3 * x - 3 = 3 * (x - 1) by ring]
    exact mul_ne_zero (by norm_num) h₁
  simp only [mul_one]
  rw [show 2 * (x - 3) / (3 * x - 3) + (3 * x - 1) / (3 * x - 3) +
      (3 * x - 1) / (3 * x - 3) = 8 / 3 by field_simp; ring,
    show (3 * x - 1) / (3 * x) + 1 + 1 = (9 * x - 1) / (3 * x) by field_simp; ring]
  symm
  field_simp
  ring

-- Client of the general theorem, including the negative-row convention at the first right edge.
example :
    let t : CircuitEdge → RatFunc ℚ := fun
      | .left => circuitArrayX 0 1
      | .right | .base => 1
    circuitArrayX 1 2 = circuitRightEdge t (fun _ => 1) (fun _ => 1) := by
  dsimp only
  have h := circuitArrayX_inductive.2.2.1 2 2 (by norm_num) le_rfl
  norm_num at h
  convert h using 2 <;> funext e <;> cases e <;> rfl

-- At the first column the two powers in Corollary 4.6 are reciprocals, not natural powers at 0.
-- Table 2 gives the diagonal entry in the cancelled form `2 * (X - 3) / (3 * X - 3)`.
example : circuitArrayX 2 2 = (2 - 8 / 3 * x + 2 / 3 * x ^ 2) / (x - 1) ^ 2 := by
  rw [circuitArrayX_small_entries.1]
  have h₁ : x - 1 ≠ 0 := by
    simpa using RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (1 : ℚ))
  rw [show 3 * x - 3 = 3 * (x - 1) by ring]
  field_simp
  ring

-- The next coefficient triple from Remark 4.7 is `(26, -72, 78)`.
example : circuitArrayX 2 3 = 2 * (13 - 36 * x + 39 * x ^ 2) / (9 * x - 1) ^ 2 := by
  rw [circuitArrayX_small_entries.2.1]
  congr 1
  ring

-- Client at the following column: the denominator now has coefficient 81.
example : circuitArrayX 2 4 = (242 - 1080 * x + 6534 * x ^ 2) / (81 * x - 1) ^ 2 := by
  rw [circuitArrayX_row_two 4 (by decide)]
  norm_num

end MetaMathlibExt
