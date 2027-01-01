/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.ThreeTypes.Balance
import Mathlib.Tactic.NormNum

/-! # The cyclic chain on small grids -/

open Domains.Biology.PopulationDynamics.ThreeTypes

-- One particle has a positive forward rate but no direct jump two steps ahead.
example {a : ℝ} (ha : 0 < a) :
    0 < rate a (particle 0) 0 ∧ transfer (particle 0) 0 = particle 1 ∧
    rate a (particle 0) 1 = 0 := by
  simp [rate, transfer, particle, ha]

-- The stationary identity includes parameters at which the limiting density is unbounded.
example (f : Counts → ℝ) :
    ∑ x ∈ grid 4, mass (1 / 2) 4 x * generator (1 / 2) f x = 0 :=
  stationary (by norm_num) 4 f

-- At switching rate one the unnormalized product is constant even on the boundary.
example (x : Counts) : raw 1 x = 1 := by
  unfold raw
  refine Finset.prod_eq_one fun i _ => ?_
  rw [add_comm, div_self (Real.Gamma_pos_of_pos (by positivity)).ne']
