/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.JointIteratedLimits

open Filter Topology

-- Row limits forced by a joint limit: the row limits must tend to the joint limit `2`.
example (x : ℕ → ℕ → ℝ) (hx : Tendsto (fun p : ℕ × ℕ ↦ x p.1 p.2) (atTop ×ˢ atTop) (𝓝 2))
    (ha : ∀ n, Tendsto (fun m ↦ x n m) atTop (𝓝 (if n = 0 then 5 else 2)))
    (hb : ∀ m, Tendsto (fun n ↦ x n m) atTop (𝓝 2)) :
    Tendsto (fun n : ℕ ↦ if n = 0 then (5 : ℝ) else 2) atTop (𝓝 2) :=
  (Real.tendsto_iterated_of_tendsto_prod hx ha hb).1

-- The first row of the alternating sequence has no limit.
example : ¬ ∃ L : ℝ, Tendsto (fun m : ℕ ↦
    (-1) ^ (0 + m) / ((min (0 + 1) (m + 1) : ℕ) : ℝ)) atTop (𝓝 L) :=
  Real.not_tendsto_rows_and_columns_alternating.1 0

-- Neither does the third column.
example : ¬ ∃ L : ℝ, Tendsto (fun n : ℕ ↦
    (-1) ^ (n + 2) / ((min (n + 1) (2 + 1) : ℕ) : ℝ)) atTop (𝓝 L) :=
  Real.not_tendsto_rows_and_columns_alternating.2 2

-- Yet the joint limit exists, so the iterated limits are the obstruction, not the joint one.
example : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
    |(-1) ^ (p.1 + p.2) / ((min (p.1 + 1) (p.2 + 1) : ℕ) : ℝ)| < 1 / 10 := by
  have h := Real.tendsto_prod_alternating.eventually (Metric.ball_mem_nhds 0
    (by norm_num : (0 : ℝ) < 1 / 10))
  filter_upwards [h] with p hp
  simpa [Metric.mem_ball, Real.dist_eq] using hp
