/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.SelfDualCenterComplementarity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Rectangular and boundary cases for self-dual centers

The first matrix has two more columns than rows. Its last two columns cancel.
-/

open Matrix Domains.Economics

namespace DomainsTest.Economics.SelfDualCenterComplementarity

private noncomputable def A : Matrix (Fin 2) (Fin 4) ℝ := !![1, 0, 1, -1; 0, -1, 2, -2]

private theorem fullRank : A.rank = 2 := by
  let B : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, -1; 0, 0; 0, 0]
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
  have h := rank_mul_le_left A B
  rw [hAB, rank_one, Fintype.card_fin] at h
  exact le_antisymm A.rank_le_height h

private noncomputable def x : Fin 4 → ℝ := ![1, 0, 3, 3]

private theorem feasible : A *ᵥ x = fun i : Fin 2 => if i.val < 1 then (1 : ℝ) else 0 := by
  funext i
  fin_cases i <;> norm_num [A, x, mulVec, dotProduct, Fin.sum_univ_four]

private theorem nonnegative : 0 ≤ x := by
  intro j
  fin_cases j <;> norm_num [x]

-- A positive slack meets a zero variable, while both positive tail variables have zero slack.
-- Only the leading multiplier is constrained by its product, and it need not equal one.
example :
    (x, ![2, -1], ![2, 1, 0, 0]) ∈
      (weightedAnalyticCenter A fullRank 1 le_rfl (by decide)).1.2 := by
  refine (selfDualWeightedAnalyticCenter_of_partial_complementarity A fullRank 1 le_rfl
    (by decide) x ![2, -1] ![2, 1, 0, 0] ?_ ?_ feasible nonnegative ?_).2
  · intro j hj
    have hj0 : j = 0 := Fin.ext (by omega)
    subst j
    change (2 : ℝ) * 1 = 2
    exact mul_one _
  · funext j
    fin_cases j <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]
  · intro j
    fin_cases j <;> norm_num

-- The entire vector is in the leading block, including any zero multipliers.
example (y : Fin 2 → ℝ) (hy : 0 ≤ y) :
    ((fun _ => 1), y, y) ∈
      (weightedAnalyticCenter (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (by simp) 2 (by decide) le_rfl).1.2 := by
  refine (selfDualWeightedAnalyticCenter_of_partial_complementarity
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (by simp) 2 (by decide) le_rfl
    (fun _ => 1) y y ?_ ?_ ?_ (fun _ => zero_le_one) hy).2
  · intro j _
    exact mul_one (y j)
  · simp
  · rw [one_mulVec]
    funext i
    exact (ite_eq_left i.isLt).symm

-- Without nonnegative slack the last two products can cancel without vanishing.
example :
    let y : Fin 2 → ℝ := ![2, 0]
    let s : Fin 4 → ℝ := ![2, 0, 2, -2]
    s = Aᵀ *ᵥ y ∧ s 0 * x 0 = y 0 ∧ s 3 < 0 ∧ s 2 * x 2 + s 3 * x 3 = 0 ∧
      (x, y, s) ∉ (weightedAnalyticCenter A fullRank 1 le_rfl (by decide)).1.2 := by
  intro y s
  refine ⟨?_, by norm_num [s, x, y], by norm_num [s], by norm_num [s, x], ?_⟩
  · funext j
    fin_cases j <;> norm_num [s, y, A, mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    have ht := (((weightedAnalyticCenter A fullRank 1 le_rfl (by decide)).2.2 x y s).mp h).2.1
    have hz := ht 2 (by decide)
    norm_num [s, x] at hz

end DomainsTest.Economics.SelfDualCenterComplementarity
