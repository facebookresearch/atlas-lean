/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.EmbeddedJumpChain
import Mathlib.Tactic.NormNum

/-! # Jump weights for unequal exit rates and for absorbing states -/

open Domains.Biology.Biophysics.EmbeddedJumpChain
open WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted (jumpProb)

noncomputable section

private def rates (y z : Bool) : ℝ :=
  if z then (if y then -1 else 1) else (if y then 2 else -2)

private def mass (z : Bool) : ℝ := if z then 2 / 3 else 1 / 3

-- The holding times differ, but jumps give both states the same weight.
example (y : Bool) : HasSum (fun z => jumpProb (Function.swap rates) z y * (2 / 3)) (2 / 3) := by
  have hn : ∀ i j, i ≠ j → 0 ≤ rates i j := by
    intro i j
    cases i <;> cases j <;> norm_num [rates]
  have exit (j : Bool) : HasSum (fun i => if i = j then 0 else rates i j) (-rates j j) := by
    convert hasSum_fintype (fun i => if i = j then 0 else rates i j) using 1
    cases j <;> norm_num [Fintype.sum_bool, rates]
  have bal (i : Bool) : HasSum (fun j => rates i j * mass j) 0 := by
    convert hasSum_fintype (fun j => rates i j * mass j) using 1
    cases i <;> norm_num [Fintype.sum_bool, rates, mass]
  have hπ : ∀ j, 0 ≤ mass j := by intro j; cases j <;> norm_num [mass]
  have hw (j : Bool) : mass j * -rates j j = 2 / 3 := by
    cases j <;> norm_num [mass, rates]
  simpa only [hw] using (stationary hn exit hπ bal y).2.2.2.2

-- Every state is absorbing, but the jump kernel is still stochastic.
example (y : ℕ) : HasSum (fun z => jumpProb (fun _ _ : ℕ => 0) y z) 1 := by
  exact (stationary (Λ := fun _ _ : ℕ => 0) (π := fun _ => 1)
    (by simp) (by simp) (by simp) (by simp) y).2.2.1
