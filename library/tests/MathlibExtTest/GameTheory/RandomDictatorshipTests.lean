/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.RandomDictatorship
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-!
# Tests for random dictatorship

* On the real line, three agents reporting `0`, `1` and `2`: the agent at `0` has cost `1`, the
  average of its distances to the reports.
* Two agents on the real line: the factor `2 - 2 / 2 = 1` bounds the expected social cost, and the
  factor `1 / 2` does not.
* The center and the leaves of the star with three arms of length one, as the origin and the unit
  vectors of `ℝ³` with the `ℓ¹` distance: random dictatorship with three agents is not weakly group
  strategyproof there, nor strongly group strategyproof.
* A constant mechanism is weakly group strategyproof.
-/

namespace MathlibExtTest.GameTheory.RandomDictatorship

open MathlibExt.GameTheory.MetricFacilityLocation
open scoped ENNReal NNReal

/-! ### Costs on the real line -/

-- Three agents report `0`, `1` and `2`; the agent at `0` has cost `(0 + 1 + 2) / 3 = 1`.
example : agentCost (![0, 1, 2] : Fin 3 → ℝ) 0 (randomDictatorship ![0, 1, 2]) = 1 := by
  rw [agentCost_randomDictatorship]
  simp only [Fin.sum_univ_three, edist_dist, Real.dist_eq]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

/-! ### The factor for two agents -/

private theorem two_sub_one : (2 - 1 : ℝ≥0) = 1 := by
  rw [show (2 : ℝ≥0) = 1 + 1 by norm_num, add_tsub_cancel_right]

example : IsApproximation (randomDictatorship : Mechanism (Fin 2) ℝ) socialCost 1 := by
  have h := (isStrategyproof_and_isApproximation_randomDictatorship (ι := Fin 2) (X := ℝ)).2.1
  norm_num [two_sub_one] at h
  exact h

example : ¬ IsApproximation (randomDictatorship : Mechanism (Fin 2) ℝ) socialCost (1 / 2) := by
  refine (isStrategyproof_and_isApproximation_randomDictatorship (ι := Fin 2) (X := ℝ)).2.2.2.1
    0 1 (by norm_num) (1 / 2) ?_
  norm_num [two_sub_one]

/-! ### The star with three arms -/

-- The `ℓ¹` distance on `ℝ³`.
abbrev L1 := WithLp 1 (Fin 3 → ℝ)

-- The leaves of the star: the unit vectors.
noncomputable def leaf (i : Fin 3) : L1 := WithLp.toLp 1 (Pi.single i 1)

theorem dist_zero_leaf (i : Fin 3) : dist (0 : L1) (leaf i) = 1 := by
  rw [PiLp.dist_eq_of_L1]
  fin_cases i <;> simp [leaf, Fin.sum_univ_three, Real.dist_eq]

theorem dist_leaf_leaf (i j : Fin 3) (h : i ≠ j) : dist (leaf i) (leaf j) = 2 := by
  rw [PiLp.dist_eq_of_L1]
  fin_cases i <;> fin_cases j <;> simp_all [leaf, Fin.sum_univ_three, Real.dist_eq] <;> norm_num

-- Random dictatorship with three agents is not weakly group strategyproof on the star.
example : ¬ IsWeaklyGroupStrategyproof (randomDictatorship : Mechanism (Fin 3) L1) :=
  (isStrategyproof_and_isApproximation_randomDictatorship (ι := Fin 3) (X := L1)).2.2.2.2 0 leaf
    dist_zero_leaf dist_leaf_leaf

-- Nor is it strongly group strategyproof there.
example : ¬ IsGroupStrategyproof (randomDictatorship : Mechanism (Fin 3) L1) := fun h =>
  (isStrategyproof_and_isApproximation_randomDictatorship (ι := Fin 3) (X := L1)).2.2.2.2 0 leaf
    dist_zero_leaf dist_leaf_leaf h.isWeaklyGroupStrategyproof

/-! ### A constant mechanism -/

example (p : PMF ℝ) : IsWeaklyGroupStrategyproof (ι := Fin 2) (fun _ => p) :=
  (isGroupStrategyproof_const p).isWeaklyGroupStrategyproof

end MathlibExtTest.GameTheory.RandomDictatorship
