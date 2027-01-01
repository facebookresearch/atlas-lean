/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.GameTheory.HedgeInCoordinationGame
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-! # Tests for two Hedge learners in the coordination game

Both players run Hedge with the same rate in the game on two actions that pays both players $1$
when they choose the same action and $0$ otherwise; $x_t$ and $y_t$ are the weights of the first
action. The trajectories are built here, from given starting weights.

* With the rate $1$, from $x_0 = 9/10$ and $y_0 = 11/100$, both weights tend to $1$.
* With the rate $1$, from $x_0 = 3/10$ and $y_0 = 6/10$, both weights tend to $0$.
* With the rate $6$, from $x_0 = 8/10$ and $y_0 = 2/10$, the sum of the weights stays $1$, and
  under independent draws of the two players they choose different actions with probability
  $17/25$ in the first round, and with probability at least $1/2$ in every round.

The examples assume no hypothesis; every hypothesis of the theorems is proved. -/

namespace CSLibExtTest.GameTheory.HedgeInCoordinationGame

open _root_.Cslib.GameTheory.HedgeInCoordinationGame
open _root_.Cslib.GameTheory.MultiplicativeWeightsZeroSum (IsHedgeTrajectory)
open _root_.MathlibExt.GameTheory
open _root_.MathlibExt.GameTheory.OptimisticHedge (expWeight expWeight_pos sum_expWeight)
open Convexity Filter Topology

-- The Hedge weights of the two players, from the starting weights `p` and `q`.
private noncomputable def pair (η : ℝ) (p q : Fin 2 → ℝ) : ℕ → (Fin 2 → ℝ) × (Fin 2 → ℝ)
  | 0 => (p, q)
  | t + 1 =>
    (expWeight (pair η p q t).1
        (fun i => η * ∑ j, IdentityCoordination.payoff i j * (pair η p q t).2 j),
      expWeight (pair η p q t).2
        (fun j => η * ∑ i, (pair η p q t).1 i * IdentityCoordination.payoff i j))

-- The Hedge weights stay positive.
private lemma pair_pos (η : ℝ) {p q : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (t : ℕ) : (∀ i, 0 < (pair η p q t).1 i) ∧ ∀ j, 0 < (pair η p q t).2 j := by
  induction t with
  | zero => exact ⟨hp, hq⟩
  | succ t ih => exact ⟨expWeight_pos ih.1 _, expWeight_pos ih.2 _⟩

-- The Hedge weights sum to `1`.
private lemma pair_sum (η : ℝ) {p q : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1) (t : ℕ) :
    ∑ i, (pair η p q t).1 i = 1 ∧ ∑ j, (pair η p q t).2 j = 1 := by
  cases t with
  | zero => exact ⟨hp1, hq1⟩
  | succ t =>
    exact ⟨sum_expWeight (pair_pos η hp hq t).1 _, sum_expWeight (pair_pos η hp hq t).2 _⟩

-- The two Hedge trajectories, as mixed strategies.
private noncomputable def traj (η : ℝ) (p q : Fin 2 → ℝ) (hp : ∀ i, 0 < p i)
    (hq : ∀ j, 0 < q j) (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1) (t : ℕ) :
    StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2) :=
  (StdSimplex.ofWeights (pair η p q t).1 (fun i => ((pair_pos η hp hq t).1 i).le)
      (pair_sum η hp hq hp1 hq1 t).1,
    StdSimplex.ofWeights (pair η p q t).2 (fun j => ((pair_pos η hp hq t).2 j).le)
      (pair_sum η hp hq hp1 hq1 t).2)

-- The weights of the trajectories are the Hedge weights.
private lemma coe_traj (η : ℝ) (p q : Fin 2 → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1) (t : ℕ) :
    ⇑(traj η p q hp hq hp1 hq1 t).1.weights = (pair η p q t).1 ∧
      ⇑(traj η p q hp hq hp1 hq1 t).2.weights = (pair η p q t).2 :=
  ⟨funext fun i => StdSimplex.ofWeights_weights (pair η p q t).1
      (fun i => ((pair_pos η hp hq t).1 i).le) (pair_sum η hp hq hp1 hq1 t).1 i,
    funext fun j => StdSimplex.ofWeights_weights (pair η p q t).2
      (fun j => ((pair_pos η hp hq t).2 j).le) (pair_sum η hp hq hp1 hq1 t).2 j⟩

-- The trajectories follow Hedge.
private lemma isHedgeTrajectory_traj (η : ℝ) (p q : Fin 2 → ℝ) (hp : ∀ i, 0 < p i)
    (hq : ∀ j, 0 < q j) (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1) :
    IsHedgeTrajectory IdentityCoordination.payoff IdentityCoordination.payoff η
      (fun t => (traj η p q hp hq hp1 hq1 t).1) (fun t => (traj η p q hp hq hp1 hq1 t).2) := by
  intro t
  rw [(coe_traj η p q hp hq hp1 hq1 (t + 1)).1, (coe_traj η p q hp hq hp1 hq1 (t + 1)).2,
    (coe_traj η p q hp hq hp1 hq1 t).1, (coe_traj η p q hp hq hp1 hq1 t).2]
  exact ⟨rfl, rfl⟩

-- The starting weights `(a, 1 - a)`.
private def start (a : ℝ) : Fin 2 → ℝ := ![a, 1 - a]

private lemma start_pos {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (i : Fin 2) : 0 < start a i := by
  fin_cases i <;> simp [start] <;> linarith

private lemma start_sum (a : ℝ) : ∑ i, start a i = 1 := by
  simp [start, Fin.sum_univ_two]

-- The run from `(9/10, 11/100)` with the rate `1`.
private noncomputable def runUp : ℕ → StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2) :=
  traj 1 (start (9 / 10)) (start (11 / 100)) (start_pos (by norm_num) (by norm_num))
    (start_pos (by norm_num) (by norm_num)) (start_sum _) (start_sum _)

-- The run from `(3/10, 6/10)` with the rate `1`.
private noncomputable def runDown : ℕ → StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2) :=
  traj 1 (start (3 / 10)) (start (6 / 10)) (start_pos (by norm_num) (by norm_num))
    (start_pos (by norm_num) (by norm_num)) (start_sum _) (start_sum _)

-- From `(9/10, 11/100)` both weights of the first action tend to `1`.
example : Tendsto (fun t => (runUp t).1.weights 0) atTop (𝓝 1) ∧
    Tendsto (fun t => (runUp t).2.weights 0) atTop (𝓝 1) := by
  unfold runUp
  refine tendsto_weight_one one_pos (isHedgeTrajectory_traj _ _ _ _ _ _ _) ?_ ?_ ?_
  · intro i
    rw [(coe_traj _ _ _ _ _ _ _ 0).1]
    exact start_pos (by norm_num) (by norm_num) i
  · intro j
    rw [(coe_traj _ _ _ _ _ _ _ 0).2]
    exact start_pos (by norm_num) (by norm_num) j
  · rw [(coe_traj _ _ _ _ _ _ _ 0).1, (coe_traj _ _ _ _ _ _ _ 0).2]
    simp [pair, start]
    norm_num

-- From `(3/10, 6/10)` both weights of the first action tend to `0`.
example : Tendsto (fun t => (runDown t).1.weights 0) atTop (𝓝 0) ∧
    Tendsto (fun t => (runDown t).2.weights 0) atTop (𝓝 0) := by
  unfold runDown
  refine tendsto_weight_zero one_pos (isHedgeTrajectory_traj _ _ _ _ _ _ _) ?_ ?_ ?_
  · intro i
    rw [(coe_traj _ _ _ _ _ _ _ 0).1]
    exact start_pos (by norm_num) (by norm_num) i
  · intro j
    rw [(coe_traj _ _ _ _ _ _ _ 0).2]
    exact start_pos (by norm_num) (by norm_num) j
  · rw [(coe_traj _ _ _ _ _ _ _ 0).1, (coe_traj _ _ _ _ _ _ _ 0).2]
    simp [pair, start]
    norm_num

-- From `(8/10, 2/10)` with the rate `6` the sum stays `1`, and under independent draws of the
-- two players they choose different actions with probability `17/25` in the first round and at
-- least `1/2` in every round.
example (t : ℕ) :
    let x := fun t => (traj 6 (start (8 / 10)) (start (2 / 10)) (start_pos (by norm_num)
      (by norm_num)) (start_pos (by norm_num) (by norm_num)) (start_sum _) (start_sum _) t).1
    let y := fun t => (traj 6 (start (8 / 10)) (start (2 / 10)) (start_pos (by norm_num)
      (by norm_num)) (start_pos (by norm_num) (by norm_num)) (start_sum _) (start_sum _) t).2
    (x t).weights 0 + (y t).weights 0 = 1 ∧
      (x 0).weights 0 * (y 0).weights 1 + (x 0).weights 1 * (y 0).weights 0 = 17 / 25 ∧
      1 / 2 ≤ (x t).weights 0 * (y t).weights 1 + (x t).weights 1 * (y t).weights 0 := by
  intro x y
  have h0 : (x 0).weights 0 + (y 0).weights 0 = 1 := by
    simp only [x, y]
    rw [(coe_traj _ _ _ _ _ _ _ 0).1, (coe_traj _ _ _ _ _ _ _ 0).2]
    simp [pair, start]
    norm_num
  have h := weight_add_eq_one (isHedgeTrajectory_traj _ _ _ _ _ _ _) h0
  refine ⟨(h t).1, ?_, (h t).2.2⟩
  simp only [x, y]
  rw [(coe_traj _ _ _ _ _ _ _ 0).1, (coe_traj _ _ _ _ _ _ _ 0).2]
  simp [pair, start]
  norm_num

end CSLibExtTest.GameTheory.HedgeInCoordinationGame
