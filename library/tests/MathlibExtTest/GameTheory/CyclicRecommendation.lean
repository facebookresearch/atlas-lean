/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.CyclicRecommendation

/-! # Uniform diagonal recommendations versus independent recommendations

The game is the same in both exercises. Only the coupling changes.
-/

open Finset MathlibExt.GameTheory.NoRegretDynamics
open MathlibExt.GameTheory.CorrelatedEquilibrium
open MathlibExt.GameTheory.CyclicRecommendation

private theorem sum_profiles (f : (Fin 2 → Fin 3) → ℝ) :
    ∑ s, f s = ∑ r : Fin 3, ∑ c : Fin 3, f ![r, c] := by
  rw [← (piFinTwoEquiv fun _ => Fin 3).symm.sum_comp, Fintype.sum_prod_type]
  rfl

-- One diagonal and one off-diagonal atom distinguish a joint law from the product of its marginals.
example : diagonalLaw ![2, 2] = 1 / 3 ∧ diagonalLaw ![2, 0] = 0 := by
  have atom (s : Fin 2 → Fin 3) : (∑ z, diagonalLaw z * (if z = s then 1 else 0)) =
      diagonalLaw s := by simp
  constructor
  · rw [← atom, diagonalLaw_expectation]
    norm_num [diagonalPlay, funext_iff, Fin.forall_fin_succ]
  · rw [← atom, diagonalLaw_expectation]
    norm_num [diagonalPlay, funext_iff, Fin.forall_fin_succ]

-- The reverse switch loses one third; swapping the row/column orientation reverses the test.
example : ∑ s, diagonalLaw s * switchGain gameCost 0 0 2 s = -(1 / 3) := by
  rw [diagonalLaw_expectation]
  norm_num [switchGain, gameCost, rowPayoff, diagonalPlay, Function.update]

-- Erasing correlation (retaining both uniform marginals) removes every pair incentive.
example : IsCorrelatedEq gameCost (fun _ => 1 / 9) 0 := by
  refine ⟨⟨fun _ => by norm_num, ?_⟩, fun i a b => ?_⟩
  · rw [sum_profiles]
    norm_num [Fin.sum_univ_three]
  · rw [sum_profiles]
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      norm_num [Fin.sum_univ_three, switchGain, gameCost, rowPayoff, Function.update]

-- A client can extract both verdicts without a custom notion of equilibrium.
example : IsCoarseCorrelatedEq gameCost diagonalLaw 0 ∧ ¬ IsCorrelatedEq gameCost diagonalLaw 0 :=
  ⟨isCoarseCorrelatedEq_diagonalLaw, not_isCorrelatedEq_diagonalLaw⟩
