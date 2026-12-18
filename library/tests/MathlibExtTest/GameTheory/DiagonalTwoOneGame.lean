/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.DiagonalTwoOneGame

/-! # Checks for a certified two-by-two zero-sum game -/

open MathlibExt.GameTheory MathlibExt.GameTheory.DiagonalTwoOneGame
open Convexity Matrix

-- A uniform row and column pair is not a Nash equilibrium for this payoff matrix.
example : ¬ LemkeHowsonWanted.IsBimatrixNash payoff (-payoff)
    (TwoByTwo.firstProbEquiv.symm ⟨1 / 2, by constructor <;> norm_num⟩)
    (TwoByTwo.firstProbEquiv.symm ⟨1 / 2, by constructor <;> norm_num⟩) := by
  rw [DiagonalTwoOneGame.isBimatrixNash_iff]
  norm_num

-- In the same numerical table with two maximizers, the top-left cell is now an equilibrium.
example : LemkeHowsonWanted.IsBimatrixNash payoff payoff (StdSimplex.single 0)
    (StdSimplex.single 0) := by
  apply (TwoByTwo.isBimatrixNash_iff payoff payoff _ _).2
  norm_num [TwoByTwo.rowGap, TwoByTwo.colGap, payoff, Matrix.of_apply, StdSimplex.weights_single]

-- Different row and column mixes expose a transposed certificate. For [[3,1],[0,2]],
-- 3q + (1-q) = 2(1-q) gives q=1/4, whereas 3p = p + 2(1-p) gives p=1/2.
example : let a : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 0, 2]
    let x := TwoByTwo.firstProbEquiv.symm ⟨1 / 2, by constructor <;> norm_num⟩
    let y := TwoByTwo.firstProbEquiv.symm ⟨1 / 4, by constructor <;> norm_num⟩
    ZeroSumLP.IsRowLPFeasible a (ZeroSumLP.splitLift x.weights (3 / 2)) ∧
      ZeroSumLP.IsColLPFeasible a (ZeroSumLP.splitLift y.weights (3 / 2)) := by
  intro a x y
  have hx : x.weights 0 = 1 / 2 := TwoByTwo.firstProbEquiv_symm_weights_zero _
  have hy : y.weights 0 = 1 / 4 := TwoByTwo.firstProbEquiv_symm_weights_zero _
  have hx' : x.weights 1 = 1 / 2 := by linarith [x.total_fin_two]
  have hy' : y.weights 1 = 3 / 4 := by linarith [y.total_fin_two]
  constructor
  · apply ZeroSumLP.isRowLPFeasible_splitLift
    intro j
    fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hx, hx', a]
  · apply ZeroSumLP.isColLPFeasible_splitLift
    intro i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hy, hy', a]

-- The shifted row and column programs admit certificates at -1/3 using the same mixes.
-- The signed split is essential for this negative objective.
example : let shifted := payoff - Matrix.of (fun _ _ => (1 : ℝ))
    let z := ZeroSumLP.splitLift mix.weights (-(1 / 3))
    ZeroSumLP.IsRowLPFeasible shifted z ∧ ZeroSumLP.IsColLPFeasible shifted z := by
  dsimp only
  constructor
  · apply ZeroSumLP.isRowLPFeasible_splitLift
    intro j
    fin_cases j <;>
      norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, payoff, Matrix.of_apply]
  · apply ZeroSumLP.isColLPFeasible_splitLift
    intro i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, payoff, Matrix.of_apply]
