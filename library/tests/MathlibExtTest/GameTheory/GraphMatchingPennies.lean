/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.GraphMatchingPennies
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-! # Weighted cycles, transient vertices, and loop cancellation -/

open Matrix Convexity Finset ProbabilityTheory
open MathlibExt.GameTheory.GraphMatchingPennies MathlibExt.GameTheory.ZeroSumOptimal

namespace MathlibExtTest.GraphMatchingPennies

private def cycle : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 2; 4, 0, 0]

private theorem cycle_nn (i j : Fin 3) : 0 ≤ cycle i j := by
  fin_cases i <;> fin_cases j <;> norm_num [cycle]

-- All three exit rates differ. Equalizing the columns forces reciprocal-rate masses,
-- not uniform row play. The directed cycle is stationary without detailed balance.
example (x : StdSimplex ℝ (Fin 3)) (hx : IsMaximinStrategy (payoff cycle) x) :
    x.weights 0 = 4 / 7 ∧ x.weights 1 = 2 / 7 ∧ x.weights 2 = 1 / 7 ∧
      ¬ IsDetailedBalance x.weights (payoff cycle) := by
  have stat := (optimal_row_iff_stationary cycle cycle_nn x).1.mp hx
  have h₁ := congrFun stat 1
  have h₂ := congrFun stat 2
  simp [payoff, vecMul, dotProduct, cycle, Fin.sum_univ_three] at h₁ h₂
  have h := x.total_of_fintype
  rw [Fin.sum_univ_three] at h
  refine ⟨by linarith, by linarith, by linarith, fun db => ?_⟩
  have eq := db 0 1
  norm_num [payoff, diagonal_apply, cycle] at eq
  linarith

-- The uniform law is the only optimal column even on this asymmetric directed cycle.
example (y : StdSimplex ℝ (Fin 3)) (hy : IsMinimaxStrategy (payoff cycle) y) :
    ∀ i, y.weights i = 1 / 3 := by
  let R (i j : Fin 3) := 0 < cycle i j
  have e01 : Relation.ReflTransGen R 0 1 := .single (by norm_num [R, cycle])
  have e12 : Relation.ReflTransGen R 1 2 := .single (by norm_num [R, cycle])
  have e20 : Relation.ReflTransGen R 2 0 := .single (by norm_num [R, cycle])
  have conn (i j : Fin 3) : Relation.ReflTransGen R i j := by
    fin_cases i <;> fin_cases j <;> first
      | exact .refl
      | assumption
      | exact e01.trans e12
      | exact e12.trans e20
      | exact e20.trans e01
  intro i
  have h := (unique_of_strongly_connected cycle cycle_nn conn).2.2.2 y hy i
  norm_num at h ⊢; exact h

private def oneWay : Matrix (Fin 2) (Fin 2) ℝ := !![7, 2; 0, 9]

private theorem oneWay_nn (i j : Fin 2) : 0 ≤ oneWay i j := by
  fin_cases i <;> fin_cases j <;> norm_num [oneWay]

-- Only the edge from zero to one matters, not the two loops. The unique optimal row is
-- pure at one; columns are optimal on the whole half-simplex, not just at its midpoint.
example (x y : StdSimplex ℝ (Fin 2)) :
    (IsMaximinStrategy (payoff oneWay) x ↔ x.weights 1 = 1) ∧
    (IsMinimaxStrategy (payoff oneWay) y ↔ y.weights 1 ≤ y.weights 0) := by
  constructor
  · rw [(optimal_row_iff_stationary oneWay oneWay_nn x).1]
    have total := x.total_of_fintype; rw [Fin.sum_univ_two] at total
    constructor
    · intro eq
      have h := congrFun eq 0
      simp [payoff, vecMul, dotProduct, oneWay, Fin.sum_univ_two] at h
      linarith
    · intro h
      have z : x.weights 0 = 0 := by linarith
      change x.weights ᵥ* payoff oneWay = (0 : Fin 2 → ℝ)
      funext j; fin_cases j <;> norm_num [payoff, vecMul, dotProduct,
        oneWay, Fin.sum_univ_two, z, h]
  · rw [optimal_column_iff oneWay oneWay_nn]
    change (∀ i : Fin 2, (∑ j : Fin 2, oneWay i j * (y.weights j - y.weights i)) ≤ 0) ↔ _
    constructor
    · intro c; have h := c 0; norm_num [oneWay, Fin.sum_univ_two] at h; linarith
    · intro h i; fin_cases i <;> norm_num [oneWay, Fin.sum_univ_two]; linarith

-- A graph with no moves at all: both players can use any distribution.
example (x y : StdSimplex ℝ (Fin 4)) :
    IsMaximinStrategy (payoff (0 : Matrix (Fin 4) (Fin 4) ℝ)) x ∧
    IsMinimaxStrategy (payoff (0 : Matrix (Fin 4) (Fin 4) ℝ)) y := by
  have nn (i j : Fin 4) : 0 ≤ (0 : Matrix (Fin 4) (Fin 4) ℝ) i j := le_rfl
  exact ⟨(optimal_row_iff_stationary _ nn x).1.mpr (by simp [payoff]),
    (optimal_column_iff _ nn y).mpr (by simp)⟩

end MathlibExtTest.GraphMatchingPennies
