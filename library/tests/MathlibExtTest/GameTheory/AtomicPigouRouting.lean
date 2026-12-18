/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AtomicPigouRouting
import Mathlib.Tactic

/-! # Tests of finite atomic routing

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.10 and Figure 8.12, p. 168, asks about a two-unit network. The five-player deviations, the tied and nonintegral optima, and the even-population cost comparison below are proved here. -/

open Finset MathlibExt.GameTheory MathlibExt.GameTheory.AtomicPigou
open PotentialGame NoRegretDynamics
open MathlibExt.GameTheory.CongestionGame (loadOf)
open scoped NNReal

-- An integer load prefix gives labellings different from the two-player exercise.
private def first (k : ℕ) (i : Fin 5) := decide (i.val < k)

-- At a half-integral bottom latency, identical loads determine the Nash property, but not
-- every socially efficient profile is Nash. This switch strictly improves the deviator's cost.
example : IsPureNash (game 5 (7 / 2)).cost (first 3) ∧
    (game 5 (7 / 2)).cost 4 (Function.update (first 2) 4 true) < (game 5 (7 / 2)).cost 4 (first 2) ∧
    Nat.card {s : Fin 5 → Bool // loadOf s true = 3} = 10 ∧
    (∀ t, socialCost (game 5 (7 / 2)).cost (first 2) ≤ socialCost (game 5 (7 / 2)).cost t) := by
  constructor
  · rw [equilibrium_iff, show loadOf (first 3) true = 3 by decide]; norm_num
  constructor
  · simp only [game, PotentialGame.CongestionGame.cost_singleton, Function.update_self]
    rw [show first 2 4 = false by decide]
    have h : (univ.filter (fun i : Fin 5 => Function.update (first 2) 4 true i = true)).card = 3 :=
      by decide
    norm_num [h]
  · refine ⟨labelled_profile_count 5 3, ?_⟩
    rw [(optimum (7 / 2) (first 2)).1, show loadOf (first 2) true = 2 by decide]; norm_num

-- At an odd integer bottom latency, adjacent loads can tie for social optimality. With
-- cost three, loads one and two both minimize, but only the latter is an equilibrium.
example : (∀ t, socialCost (game 5 3).cost (first 1) ≤ socialCost (game 5 3).cost t) ∧
    (∀ t, socialCost (game 5 3).cost (first 2) ≤ socialCost (game 5 3).cost t) ∧
    ¬IsPureNash (game 5 3).cost (first 1) ∧ IsPureNash (game 5 3).cost (first 2) := by
  have a : loadOf (first 1) true = 1 := by decide
  have b : loadOf (first 2) true = 2 := by decide
  rw [(optimum 3 (first 1)).1, (optimum 3 (first 2)).1, equilibrium_iff, equilibrium_iff, a, b]
  norm_num

-- For 2q players and constant latency 2q, routing all traffic on the top link is an actual
-- equilibrium of cost 4q²; the minimum is 3q². This includes the empty population at q=0.
example (q : ℕ) : let n := 2 * q
    let c := (n : ℝ≥0)
    let s : Fin n → Bool := fun _ => true
    IsPureNash (game n c).cost s ∧ socialCost (game n c).cost s = 4 * (q : ℝ) ^ 2 ∧
      IsLeast (Set.range (socialCost (game n c).cost)) (3 * (q : ℝ) ^ 2) := by
  let n := 2 * q
  let s : Fin n → Bool := fun _ => true
  have h : loadOf s true = n := by simp [s, loadOf]
  change IsPureNash (game n n).cost s ∧ _
  constructor
  · rw [equilibrium_iff, h]; simp
  constructor
  · rw [total_latency (n : ℝ≥0) s, h]; simp [n]; ring
  · have floor : ⌊(((n : ℝ≥0) : ℝ) + 1) / 2⌋₊ = q := by
      apply (Nat.floor_eq_iff (by positivity)).mpr
      simp [n]; constructor <;> linarith
    have hopt := (optimum (n : ℝ≥0) s).2
    rw [floor, min_eq_right (show q ≤ n by dsimp [n]; omega)] at hopt
    convert hopt using 1; push_cast [n]; ring
