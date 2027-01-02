/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CentipedeLearners
import Mathlib.Tactic

/-!
# Tests for learners in the centipede game

* With $5$ nodes, if the first player plans to take at node $3$ and the second at node $4$, the
  game stops at node $3$ with payoffs $4$ and $2$.
* With $5$ nodes, the law that gives probability $1/2$ to these plans and $1/2$ to passing
  everywhere is a coarse correlated equilibrium with $\varepsilon = 0$; it reaches the end with
  probability $1/2$, has mean welfare $8$ and mean payoffs $9/2$ and $7/2$, and its two rounds
  have no positive regret.
* With $1$ node a coarse correlated equilibrium with $\varepsilon = 0$ reaches the end with
  probability at most $1/2$, and with $2$ nodes its mean welfare is at most $2$.
* With $4$ nodes every correlated equilibrium stops at node $1$.
* With $6$ nodes, $T \ge 1$ rounds without positive conditional regret stop at node $1$.

The examples with $1$, $2$ and $4$ nodes assume a coarse correlated or a correlated equilibrium,
and the last example assumes $T \ge 1$ and conditional regrets at most $0$; every other hypothesis
is proved.
-/

open Finset
open MathlibExt.GameTheory.NoRegretDynamics (IsCoarseCorrelatedEq regret)
open MathlibExt.GameTheory.CorrelatedEquilibrium (IsCorrelatedEq condRegret)
open MathlibExt.GameTheory.CentipedeLearners

namespace MathlibExtTest.GameTheory.CentipedeLearners

-- The first player takes at node 3, the second at node 4 (with 5 nodes).
private def early : ∀ j, Plan 5 j := fun j => match j with
  | false => (1 : Plan 5 false)
  | true => (1 : Plan 5 true)

-- Both players pass at every node (with 5 nodes).
private def late : ∀ j, Plan 5 j := fun j => match j with
  | false => (3 : Plan 5 false)
  | true => (2 : Plan 5 true)

-- The game stops at node 3, with payoffs 4 and 2.
example : stopNode 5 early = 3 ∧ payoff 5 false early = 4 ∧ payoff 5 true early = 2 := by
  have h : stopNode 5 early = 3 := by decide
  refine ⟨h, ?_, ?_⟩ <;> simp [payoff, h, MathlibExt.GameTheory.Centipede.takePayoff]

-- The law with probability 1/2 on each of the two pairs.
example : IsCoarseCorrelatedEq (fun j s => -payoff 5 j s)
      (fun s => (if s = early then 1 / 2 else 0) + (if s = late then 1 / 2 else 0)) 0 ∧
    ∑ s, ((if s = early then 1 / 2 else 0) + (if s = late then 1 / 2 else 0)) *
      (if 5 < stopNode 5 s then (1 : ℝ) else 0) = 1 / 2 ∧
    ∑ s, ((if s = early then 1 / 2 else 0) + (if s = late then 1 / 2 else 0)) *
      (payoff 5 false s + payoff 5 true s) = 8 ∧
    ∑ s, ((if s = early then 1 / 2 else 0) + (if s = late then 1 / 2 else 0)) *
      payoff 5 false s = 9 / 2 ∧
    ∑ s, ((if s = early then 1 / 2 else 0) + (if s = late then 1 / 2 else 0)) *
      payoff 5 true s = 7 / 2 ∧
    ∀ j a, regret (fun j s => -payoff 5 j s) ![early, late] j a ≤ 0 := by
  have h₁ : ∀ j, 5 - 2 ≤ takeNode 5 j (early j) ∧ takeNode 5 j (early j) ≤ 5 - 1 := by decide
  have h₂ : ∀ j, 5 < takeNode 5 j (late j) := by decide
  obtain ⟨hc, he, hw, hL, hO, hr, -⟩ :=
    isCoarseCorrelatedEq_half_end (by norm_num) h₁ h₂ (μ := fun s =>
      (if s = early then 1 / 2 else 0) + (if s = late then 1 / 2 else 0)) fun s => rfl
  have h2 : decide (2 ∣ 5) = false := by decide
  rw [h2] at hL hO
  simp only [Bool.not_false] at hO
  refine ⟨hc, he, ?_, ?_, ?_, hr⟩
  · rw [hw]; norm_num
  · rw [hL]; norm_num
  · rw [hO]; norm_num

-- With 1 node, the end has probability at most 1/2.
example {μ : (∀ j, Plan 1 j) → ℝ} (hμ : IsCoarseCorrelatedEq (fun j s => -payoff 1 j s) μ 0) :
    ∑ s, μ s * (if 1 < stopNode 1 s then 1 else 0) ≤ 1 / 2 := by
  have := sum_end_le le_rfl hμ
  rwa [add_zero] at this

-- With 2 nodes, the mean welfare is at most 2.
example {μ : (∀ j, Plan 2 j) → ℝ} (hμ : IsCoarseCorrelatedEq (fun j s => -payoff 2 j s) μ 0) :
    ∑ s, μ s * (payoff 2 false s + payoff 2 true s) ≤ 2 := by
  have := sum_welfare_le le_rfl hμ
  norm_num at this ⊢
  linarith

-- With 4 nodes, every correlated equilibrium stops at node 1.
example {μ : (∀ j, Plan 4 j) → ℝ} (hμ : IsCorrelatedEq (fun j s => -payoff 4 j s) μ 0) :
    ∀ s, μ s ≠ 0 → stopNode 4 s = 1 :=
  (stopNode_eq_one_of_isCorrelatedEq (by norm_num) hμ).1

-- With 6 nodes, play without positive conditional regret stops at node 1.
example {T : ℕ} [NeZero T] (play : Fin T → ∀ j, Plan 6 j)
    (h : ∀ j (a b : Plan 6 j), condRegret (fun j s => -payoff 6 j s) play j a b ≤ 0) :
    ∀ t, stopNode 6 (play t) = 1 :=
  (learners play 0).2 (by norm_num) h

end MathlibExtTest.GameTheory.CentipedeLearners
