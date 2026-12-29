/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.PeriodicCaputoChemostat

/-! # Tests for the periodic fractional chemostat -/

open PeriodicCaputoChemostat

-- Contois saturation depends on biomass as well as substrate.
example : growth 4 3 (10 / 3) (10 / 3) = 1 := by
  norm_num [growth, MathlibExt.Biology.Dynamics.MichaelisMenten.mmRate]

-- The same non-washout state solves both balances for every window length and fractional order.
example (L α : ℝ) : ∀ t, BalancesAt L α 1 5 2 4 3 (fun _ ↦ 1)
    (fun _ ↦ 10 / 3) (fun _ ↦ 10 / 3) t := by
  have h := constant_equilibria L α (θ := 1) (S := 5) (Y := 2) (μ := 4) (K := 3) (d := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (h.2.2.2.2 _ _).2 (Or.inr (by norm_num))

-- A zero dilution rate admits constant, nonzero mass deficits: the lower bound matters.
example (L α : ℝ) : (∀ t, BalancesAt L α 1 5 2 4 3 (fun _ ↦ 0) (fun _ ↦ 3) (fun _ ↦ 0) t) ∧
    (2 : ℝ) * (5 - 3) - 0 ≠ 0 := by
  constructor
  · intro t; simp [BalancesAt]
  · norm_num
