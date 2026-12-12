/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ResourceAllocationSIS
import Mathlib.Tactic.NormNum

/-!
# Tests for the SIS resource-allocation results

Concrete sub-populations and a concrete Hessian diagonal.
-/

open Domains.Biology.Epidemiology.ResourceAllocationSIS

private noncomputable def demo : Params := ⟨2, 1 / 2, 100, 3⟩

private theorem demo_admissible : demo.Admissible where
  one_lt_beta := by norm_num [demo]
  eta_pos := by norm_num [demo]
  size_pos := by norm_num [demo]
  cost_pos := by norm_num [demo]

-- `β = 2` and `η = 1/2` give an untreated endemic level of `1/2` and a treated level of `1/4`.
example : untreatedEndemic demo = 1 / 2 ∧ treatedEndemic demo = 1 / 4 := by
  norm_num [untreatedEndemic, treatedEndemic, demo]

-- Algebraic knapsack value: `(C₀ - C_T) N = η N / β = 25`.
example : knapsackValue demo = 25 := by
  norm_num [knapsackValue, untreatedEndemic, treatedEndemic, demo]

-- `η = 1/2` equals `(β - 1)/2`, so this sub-population is not in the bistable regime.
example : ¬ treatedEndemic demo < untreatedEndemic demo / 2 := by
  rw [treatedEndemic_lt_half_iff demo_admissible]
  norm_num [demo]

-- The quadratic expression peaks at `I₀ = C₀/2 = 1/4`, with value `β C₀²/(4η) = 1/4`.
example : quadraticThresholdBranch demo (1 / 4) = 1 / 4 := by
  norm_num [quadraticThresholdBranch, untreatedEndemic, demo]

example : quadraticThresholdBranch demo (1 / 10) ≤ 1 / 4 := by
  have := quadraticThresholdBranch_le demo_admissible (1 / 10)
  norm_num [untreatedEndemic, demo] at this ⊢
  linarith

-- A Hessian with a negative diagonal entry is not positive semidefinite.
example : ¬ (!![(-1 : ℝ), 0; 0, 1]).PosSemidef :=
  not_posSemidef_of_diag_neg (i := 0) (by norm_num)
