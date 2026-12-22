/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.RoadRestaurants
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-! # Co-located outlets, distinct interval lengths and nonunique restaurant lotteries -/

open Matrix Convexity
open MathlibExt.GameTheory.RoadRestaurants MathlibExt.GameTheory.ZeroSumOptimal

namespace MathlibExtTest.RoadRestaurants

-- The illustrated placement (left versus two at right) serves half the road. Sharing left
-- with one rival and facing the other at center shrinks that share to 3/16, not 3/8.
-- Putting all outlets at center splits all customers three ways.
example : visitShare 1 3 3 = 1 / 2 ∧ visitShare 1 1 2 = 3 / 16 ∧ visitShare 2 2 2 = 1 / 3 := by
  have entry (i : Fin 3) (j : Fin 6) := congrFun (congrFun roadGame_entries i) j
  have a := entry 0 5
  have b := entry 0 1
  have c := entry 1 3
  norm_num [roadGame, placement] at a b c
  exact ⟨a, b, c⟩

-- With no central outlet in its lottery, the first firm can bias the end sites as far as
-- two to one. The optimality boundary includes equality but excludes any greater bias.
example (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ p : StdSimplex ℝ (Fin 3), p.weights 0 = a ∧ p.weights 1 = 0 ∧ p.weights 2 = 1 - a ∧
      (IsMaximinStrategy roadGame p ↔ 1 / 3 ≤ a ∧ a ≤ 2 / 3) := by
  let p := StdSimplex.ofWeights (fun i : Fin 3 => ![a, 0, 1 - a] i)
    (fun i => by fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three])
  refine ⟨p, by simp [p], by simp [p], by simp [p], ?_⟩
  rw [(optimal_lotteries p (.single 2)).1]
  have w₀ : p.weights 0 = a := by simp [p]
  have w₁ : p.weights 1 = 0 := by simp [p]
  have w₂ : p.weights 2 = 1 - a := by simp [p]
  simp only [w₀, w₁, w₂, add_zero]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

-- A two-outlet rival that doubles up at either extreme is not playing a minimax law.
example : ¬ IsMinimaxStrategy roadGame (.single 0) ∧
    ¬ IsMinimaxStrategy roadGame (.single 5) := by
  have ne (j : Fin 6) (hj : j ≠ 2) : ¬ IsMinimaxStrategy roadGame (.single j) := by
    intro opt
    have eq := (optimal_lotteries (.single 1) (.single j)).2.mp opt
    have e := congrArg (fun s : StdSimplex ℝ (Fin 6) => s.weights j) eq
    simp [hj.symm] at e
  exact ⟨ne 0 (by decide), ne 5 (by decide)⟩

end MathlibExtTest.RoadRestaurants
