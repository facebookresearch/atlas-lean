/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Separations.OpenGasLiquidContactor
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Domains.Chemistry.Separations.OpenGasLiquidContactor

-- The four ports carry rates 5, 4, 3, 3 (gas in/out, liquid in/out), and transfer is 2.
private theorem unit_feed_phase_balances :
    HasDerivAt (fun s : ℝ => 4 - s) (5 - 4 - 2) 0 ∧
    HasDerivAt (fun s : ℝ => 8 + 2 * s) (3 - 3 + 2) 0 := by
  constructor
  · norm_num
    exact (hasDerivAt_id' (0 : ℝ)).const_sub (4 : ℝ)
  · norm_num
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).const_add (8 : ℝ)

-- Compute the unit-feed derivative by differentiating the combined affine amount.
example : (5 + 3 - 4 - 3 : ℝ) = 1 ∧
    HasDerivAt (fun s : ℝ => (4 - s) + (8 + 2 * s)) 1 0 := by
  refine ⟨by norm_num, ?_⟩
  rw [show (fun s : ℝ => (4 - s) + (8 + 2 * s)) = (fun s => 12 + s) by funext s; ring]
  exact (hasDerivAt_id' (0 : ℝ)).const_add (12 : ℝ)

-- Reverse transfer (-3) and negative net feed (-2) are also compatible with the model.
example : HasDerivAt (fun s : ℝ => 1 + 2 * s) (2 - 3 - (-3)) 0 ∧
    HasDerivAt (fun s : ℝ => 3 - 4 * s) (1 - 2 + (-3)) 0 ∧
    (2 + 1 - 3 - 2 : ℝ) = -2 ∧
    deriv (fun s : ℝ => (1 + 2 * s) + (3 - 4 * s)) 0 = -2 := by
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · norm_num
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).const_add (1 : ℝ)
  · norm_num
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (4 : ℝ)).const_sub (3 : ℝ)
  · rw [show (fun s : ℝ => (1 + 2 * s) + (3 - 4 * s)) = (fun s => 4 - 2 * s) by funext s; ring]
    simp

-- Steady stocks, with transfer 2 and nonzero external rates in both phases.
example : HasDerivAt (fun _ : ℝ => (4 : ℝ)) (5 - 3 - 2) 0 ∧
    HasDerivAt (fun _ : ℝ => (8 : ℝ)) (1 - 3 + 2) 0 ∧
    deriv (fun _ : ℝ => (4 : ℝ)) 0 = 0 ∧ deriv (fun _ : ℝ => (8 : ℝ)) 0 = 0 ∧
    (5 + 1 : ℝ) = 3 + 3 := by
  have hg := hasDerivAt_const (0 : ℝ) (4 : ℝ)
  have hl := hasDerivAt_const (0 : ℝ) (8 : ℝ)
  refine ⟨?_, ?_, hg.deriv, hl.deriv, by norm_num⟩
  · convert hg using 1
    norm_num
  · convert hl using 1
    norm_num

-- Client check: obtain the unit-feed specialization through the public theorem.
example : HasDerivAt (fun s : ℝ => (4 - s) + (8 + 2 * s)) 1 0 := by
  obtain ⟨hg, hl⟩ := unit_feed_phase_balances
  exact (external_balance _ _ 0 5 4 3 3 2 hg hl).2.2.2 (by norm_num)
