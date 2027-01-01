/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.GameTheory.HedgeEquilibriumLimits
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for last iterates of Hedge

Duplicate the first row and column of matching pennies. An interior equilibrium
and an equilibrium on a proper face coexist. The uniform start is neither.
-/

namespace CSLibExtTest.GameTheory.HedgeEquilibriumLimits

open Convexity Filter
open scoped Topology
open Cslib.GameTheory.MultiplicativeWeightsZeroSum
open MathlibExt.GameTheory.LemkeHowsonWanted
open MathlibExt.Probability.LearningTheory.NoRegretEquilibrium (avgStrategy)

private def A (i j : Fin 3) : ℝ :=
  if i = 2 then (if j = 2 then 1 else -1) else (if j = 2 then -1 else 1)

private def B (i j : Fin 3) : ℝ := -A i j

private noncomputable def interior : StdSimplex ℝ (Fin 3) :=
  StdSimplex.ofWeights ![1/4, 1/4, 1/2] (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])

private noncomputable def face : StdSimplex ℝ (Fin 3) :=
  StdSimplex.ofWeights ![1/2, 0, 1/2] (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])

private noncomputable def start : StdSimplex ℝ (Fin 3) :=
  StdSimplex.ofWeights (fun _ => 1/3) (by intro; norm_num) (by norm_num)

private theorem full (i : Fin 3) : 0 < interior.weights i := by
  fin_cases i <;> norm_num [interior]

private theorem equilibrium : IsBimatrixNash A B interior interior := by
  rw [isBimatrixNash_iff_forall_pure_deviation_le]
  constructor <;> intro i <;> fin_cases i <;>
    norm_num [bilinPayoff, B, A, interior, Fin.sum_univ_succ, Finsupp.single_apply]

private theorem boundary : IsBimatrixNash A B face face := by
  rw [isBimatrixNash_iff_forall_pure_deviation_le]
  constructor <;> intro i <;> fin_cases i <;>
    norm_num [bilinPayoff, B, A, face, Fin.sum_univ_succ, Finsupp.single_apply]

example : face.weights 1 = 0 := by simp [face]

-- The boundary equilibrium itself is fixed, so exclusion needs the start condition.
example (η : ℝ) : IsHedgeTrajectory A B η (fun _ => face) (fun _ => face) := by
  intro t
  constructor
  · exact (MathlibExt.GameTheory.OptimisticHedge.expWeight_const
      face.total_of_fintype (c := 0) (by
        intro i
        fin_cases i <;> norm_num [A, face, Fin.sum_univ_succ])).symm
  · exact (MathlibExt.GameTheory.OptimisticHedge.expWeight_const
      face.total_of_fintype (c := 0) (by
        intro i
        fin_cases i <;> norm_num [B, A, face, Fin.sum_univ_succ])).symm

example (η : ℝ) (hη : 0 < η) (x y : ℕ → StdSimplex ℝ (Fin 3))
    (hx : x 0 = start) (hy : y 0 = start) (run : IsHedgeTrajectory A B η x y) :
    ¬ Tendsto (fun t => (⇑(x t).weights, ⇑(y t).weights)) atTop
        (𝓝 (⇑face.weights, ⇑face.weights)) := by
  have hne : ¬ IsBimatrixNash A B (x 0) (y 0) := by
    rw [hx, hy, isBimatrixNash_iff_forall_pure_deviation_le]
    intro h
    have hh := h.2 2
    norm_num [bilinPayoff, B, A, start, Fin.sum_univ_succ, Finsupp.single_apply] at hh
  have game := hedge_last_iterate_excludes_all_nash.1 A B 0 (by simp [B])
    interior interior equilibrium full full
  exact (game.1 η hη x y (by intro; norm_num [hx, start])
    (by intro; norm_num [hy, start]) run).2.1 hne |>.2 face face boundary

example (U : Set (StdSimplex ℝ (Fin 3) × StdSimplex ℝ (Fin 3))) (ho : IsOpen U)
    (hu : ∀ p q, IsBimatrixNash A B p q → (p, q) ∈ U) :
    ∀ᶠ T : ℕ in atTop, ∀ (hT : 0 < T) (x y : ℕ → StdSimplex ℝ (Fin 3)),
      x 0 = start → y 0 = start → IsHedgeTrajectory A B (1 / Real.sqrt T) x y →
      (avgStrategy hT (fun t => x t), avgStrategy hT (fun t => y t)) ∈ U :=
  (hedge_last_iterate_excludes_all_nash.1 A B 0 (by simp [B])
    interior interior equilibrium full full).2 start start
    (by intro; norm_num [start]) (by intro; norm_num [start]) U ho hu

end CSLibExtTest.GameTheory.HedgeEquilibriumLimits
