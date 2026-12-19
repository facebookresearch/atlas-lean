/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Nodal
import Mathlib.Tactic.NormNum

open Polynomial Polynomial.Chebyshev

-- At degree one the nodal polynomial vanishes at the right endpoint.
example : (extremaNodal 1).eval 1 = 0 := by
  simpa using eval_extremaNodal_cos 1 0

-- At the two endpoints and the unique interior node in degree two, the derivatives are
-- positive, negative and positive, with twice the magnitude at the endpoints.
example : (extremaNodal 2).derivative.eval 1 = 8 ∧
    (extremaNodal 2).derivative.eval 0 = -4 ∧ (extremaNodal 2).derivative.eval (-1) = 8 := by
  have h0 := eval_derivative_extremaNodal_node (n := 2) (j := 0) (by decide) (by decide)
  have h1 := eval_derivative_extremaNodal_node (n := 2) (j := 1) (by decide) (by decide)
  have h2 := eval_derivative_extremaNodal_node (n := 2) (j := 2) (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · norm_num [node_eq_one] at h0
    exact h0
  · norm_num [node] at h1
    exact h1
  · norm_num [node_eq_neg_one (by decide : (2 : ℕ) ≠ 0)] at h2
    exact h2
