/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.HJBFeedbackHarvesting
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum

/-! # Boundary and derivative tests for the harvesting feedback law -/

@[expose] public section

open StochasticHarvesting Set

-- With positive stock, price and cost, the stock shadow price alone can shut off harvesting.
example : (feedbackEffort (fun _ x ↦ x) 1 1 1 1 (by norm_num : (0 : ℝ) ≤ 3) 0 2 : ℝ) = 0 := by
  norm_num [feedbackEffort, coe_projIcc, deriv_id'']

-- With derivative one, prices 3 and 9 put the same stock in the interior and at the cap.
example : (feedbackEffort (fun _ x ↦ x) 3 1 1 1 (by norm_num : (0 : ℝ) ≤ 3) 0 2 : ℝ) = 3 / 2 ∧
    (feedbackEffort (fun _ x ↦ x) 9 1 1 1 (by norm_num : (0 : ℝ) ≤ 3) 0 2 : ℝ) = 3 := by
  norm_num [feedbackEffort, coe_projIcc, deriv_id'']

-- At x = 2, V = x² has curvature 2. Changing σ from 1 to 2 adds 12 to the HJB expression.
example : hjbIntegrand (fun _ x ↦ x ^ 2) (fun _ ↦ 3) 5 1 1 2 2 1 0 2 1 -
    hjbIntegrand (fun _ x ↦ x ^ 2) (fun _ ↦ 3) 5 1 1 2 1 1 0 2 1 = 12 := by
  have hd : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := by
    funext x
    norm_num [deriv_pow_field]
  norm_num [hjbIntegrand, hd]

-- A constant candidate with zero discount loss and nonpositive marginal revenue solves
-- the pointwise equation: the zero effort earns zero and every other effort earns less.
example : IsGreatest (hjbIntegrand (fun _ _ ↦ 0) (fun _ ↦ 1) 1 1 2 1 1 1 0 1 '' Icc 0 3) 0 := by
  have h := hjb_iff_reduced (V := fun _ _ ↦ 0) (fun _ ↦ 1) 1 1 2 1 1
    (t := 0) (x := 1) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 3)
    (hasDerivAt_const 0 0) (hasDerivAt_const 1 0) (by simpa using hasDerivAt_const (1 : ℝ) (0 : ℝ))
  simpa using h.mpr (by norm_num [ConcaveQuadratic.boundedValue])
