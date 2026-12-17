/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Regression.LeastSquares
import CSLibExt.MachineLearning.Regression.NuSVR

/-! # Numerical and boundary tests for linear ν-SVR -/

namespace CSLibExtTest.MachineLearning.Regression.NuSVR

open Matrix Cslib.MachineLearning NuSVR

noncomputable section

-- Two observations, one predictor, nonzero intercept; the signed dual weights are (-1/2, 1/2).
private def B : Matrix (Fin 2) (Fin 1) ℝ := !![-1; 1]
private def m : Fin 2 → ℝ := ![1, 5]
private def fit : Fit 1 := (fun _ ↦ 1, 3, 1)
private def d : Multipliers 2 := (![0, 1 / 2], ![1 / 2, 0])

private theorem box_balance_budget : dualFeasible 2 (1 / 2) d := by
  norm_num [dualFeasible, d, Fin.forall_fin_two, Fin.sum_univ_two, Set.mem_Icc]

private theorem matching_values : dualObjective B m d = 3 / 2 ∧
    reducedObjective B m 2 (1 / 2) fit = 3 / 2 := by
  norm_num [dualObjective, dualWeight, Matrix.vecMul, Pi.sub_apply, dotProduct, reducedObjective,
    penalty, tubeLoss, NuSVR.residual, Matrix.mulVec, B, m, d, fit,
    Fin.sum_univ_two, Fin.sum_univ_one, abs_of_nonpos, max_def]

-- Equality against a nonzero feasible dual witness certifies the numerical global optimum.
example : IsMinOn (reducedObjective B m 2 (1 / 2)) {x | 0 ≤ x.2.2} fit := by
  apply isMinOn_iff.mpr
  intro x hx
  rw [matching_values.2, ← matching_values.1, ← primalObjective_withSlacks B m 2 (1 / 2) hx]
  exact weak_duality (withSlacks_mem B m hx) box_balance_budget

-- The matrix operations agree with the signed dual combination and the fitted residuals.
example : residual B m fit 0 = -1 ∧ residual B m fit 1 = 1 := by
  norm_num [NuSVR.residual, Matrix.mulVec, dotProduct, B, m, fit, Fin.sum_univ_one]

example : dualWeight B d = fun _ ↦ 1 := by
  funext k
  norm_num [dualWeight, Matrix.vecMul, Pi.sub_apply, dotProduct, B, d, Fin.sum_univ_two]

-- A fit with violations on both sides pays C/G times the sum, not the sum or the mean alone.
example : reducedObjective B m 3 (1 / 2) (fun _ ↦ 0, 4, 1 / 2) = 21 / 4 := by
  norm_num [reducedObjective, penalty, tubeLoss, NuSVR.residual, Matrix.mulVec, dotProduct, B, m,
    Fin.sum_univ_two, Fin.sum_univ_one, max_def]

-- The two directional slacks cannot be interchanged.
example : (((fun _ ↦ 0, 0, 1), fun _ ↦ 0, fun _ ↦ 2) : PrimalPoint 1 1) ∈
    feasible 0 (fun _ ↦ -3) := by
  norm_num [feasible, NuSVR.residual, Matrix.mulVec, dotProduct]

example : (((fun _ ↦ 0, 0, 1), fun _ ↦ 2, fun _ ↦ 0) : PrimalPoint 1 1) ∉
    feasible 0 (fun _ ↦ -3) := by
  norm_num [feasible, NuSVR.residual, Matrix.mulVec, dotProduct]

example : tubeLoss (-3) 1 = 2 ∧ tubeLoss (-1) 1 = 0 ∧ tubeLoss (1 / 2) 1 = 0 := by
  norm_num [tubeLoss, abs_of_nonpos, max_def]

-- The slack reduction requires a nonnegative half-width.
example : tubeLoss 0 (-1) ≠ max ((0 : ℝ) - (-1)) 0 + max (-0 - (-1)) 0 := by
  norm_num [tubeLoss, max_def]

-- With negative cost even nonnegative extra slack can beat the reduced objective.
example : let z : PrimalPoint 1 1 := ((0, 0, 0), 1, 1)
    z ∈ feasible 0 0 ∧ primalObjective (-1) 0 z < reducedObjective (G := 1) 0 0 (-1) 0 z.1 := by
  norm_num [primalObjective, reducedObjective, feasible, NuSVR.residual, tubeLoss, penalty,
    Fin.sum_univ_one]

-- Each invalid multiplier pair violates a different dual constraint.
example : ¬ dualFeasible 2 (1 / 2) ((![0, 1], ![0, 0]) : Multipliers 2) := by
  norm_num [dualFeasible, Fin.forall_fin_two, Fin.sum_univ_two, Set.mem_Icc]

example : ¬ dualFeasible 2 (1 / 2) ((![0, 1], ![1, 0]) : Multipliers 2) := by
  norm_num [dualFeasible, Fin.forall_fin_two, Fin.sum_univ_two, Set.mem_Icc]

-- Nonnegativity, balance and the saturated mass budget all hold; only the first upper cap fails.
example : let d : Multipliers 3 := (![3 / 2, 0, 0], ![0, 3 / 4, 3 / 4]);
    (∀ g, 0 ≤ d.1 g ∧ 0 ≤ d.2 g ∧ d.2 g ≤ 1 ∧ (g ≠ 0 → d.1 g ≤ 1)) ∧
    (∑ g, (d.1 g - d.2 g)) = 0 ∧ (∑ g, (d.1 g + d.2 g)) = 3 ∧
    1 < d.1 0 ∧ ¬ dualFeasible 3 1 d := by
  norm_num [dualFeasible, Fin.forall_fin_succ, Fin.sum_univ_three, Set.mem_Icc]

example : ¬ dualFeasible 2 1 ((![0, 0], ![-1 / 4, 1 / 4]) : Multipliers 2) := by
  norm_num [dualFeasible, Fin.forall_fin_two, Fin.sum_univ_two, Set.mem_Icc]

-- At ν = 1 the slope can be unique while both intercept and width have ties.
private theorem flat_min {b e : ℝ}
    (h : reducedObjective (K := 1) 0 (![-1, 1] : Fin 2 → ℝ) 1 1
      (fun _ ↦ 0, b, e) = 1) :
    IsMinOn (reducedObjective (K := 1) 0 (![-1, 1] : Fin 2 → ℝ) 1 1)
      {x | 0 ≤ x.2.2} (fun _ ↦ 0, b, e) := by
  have hd : dualFeasible 1 1 d := by
    norm_num [dualFeasible, d, Fin.forall_fin_two, Fin.sum_univ_two, Set.mem_Icc]
  have hv : dualObjective (K := 1) 0 (![-1, 1] : Fin 2 → ℝ) d = 1 := by
    norm_num [dualObjective, dualWeight, Matrix.vecMul, Pi.sub_apply, dotProduct, penalty, d,
      Fin.sum_univ_two, Fin.sum_univ_one]
  apply isMinOn_iff.mpr
  intro x hx
  rw [h, ← primalObjective_withSlacks _ _ 1 1 hx]
  exact hv.ge.trans (weak_duality (withSlacks_mem _ _ hx) hd)

example : ∃ x y : Fit 1, x.2.1 ≠ y.2.1 ∧ x.2.2 ≠ y.2.2 ∧ x.1 = y.1 ∧
    (∀ z ∈ ({x, y} : Set (Fit 1)), 0 ≤ z.2.2 ∧
      IsMinOn (reducedObjective 0 (![-1, 1] : Fin 2 → ℝ) 1 1) {t | 0 ≤ t.2.2} z) := by
  refine ⟨(fun _ ↦ 0, 1, 0), (fun _ ↦ 0, 0, 1), by norm_num, by norm_num, rfl, ?_⟩
  intro z hz
  rcases hz with rfl | rfl <;> constructor
  all_goals norm_num
  all_goals
    apply flat_min
    norm_num [reducedObjective, penalty, tubeLoss, NuSVR.residual, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, max_def]

-- Relative weights clip negative slopes before normalization.
example : fractions (![-2, 1, 3] : Fin 3 → ℝ) = some ![0, 1 / 4, 3 / 4] := by
  norm_num [fractions, Fin.sum_univ_three, max_def]
  funext k
  fin_cases k <;> norm_num

example : fractions (![-2, 0] : Fin 2 → ℝ) = none := by
  rw [fractions_eq_none_iff, Fin.forall_fin_two]; norm_num

example : fractions (fun k : Fin 0 ↦ Fin.elim0 k) = none := by simp [fractions]

-- Negative rescaling is not an invariance.
example : fractions (fun _ : Fin 1 ↦ (-1 : ℝ)) ≠ fractions (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  norm_num [fractions, Fin.sum_univ_one, max_def]

-- The first fit fails; the third, not the second, reconstructs the mixture exactly.
private def candidates (ν : ℝ) : Fin 2 → ℝ :=
  if ν = 1 / 4 then ![-1, 0] else if ν = 1 / 2 then ![1, 0] else ![0, 1]

example : selectFractions (LeastSquares.rss !![0, 1] ![1]) [1 / 4, 1 / 2, 3 / 4] candidates =
    some ![0, 1] := by
  norm_num [selectFractions, List.filterMap_cons, List.argmin_cons, candidates, fractions,
    LeastSquares.rss_eq_sum, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]
  funext k
  fin_cases k <;> norm_num

-- Distinct successful candidates with equal RSS: the earlier successful ν wins.
example : selectFractions (LeastSquares.rss (0 : Matrix (Fin 1) (Fin 2) ℝ) ![1])
    [1 / 4, 1 / 2, 3 / 4] candidates = some ![1, 0] := by
  norm_num [selectFractions, List.filterMap_cons, List.argmin_cons, candidates, fractions,
    LeastSquares.rss_eq_sum, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]
  funext k
  fin_cases k <;> norm_num

end

end CSLibExtTest.MachineLearning.Regression.NuSVR
