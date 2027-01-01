/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.QuadraticExpansionAtMaximum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

open Asymptotics
open scoped Topology

-- A nonconstant smooth function whose maximum has degenerate Hessian.
example : (fun x : ℝ ↦ (0 : ℝ) - (-x^4) +
    iteratedFDeriv ℝ 2 (fun y : ℝ ↦ -y^4) 0 (fun _ ↦ x) / 2) =O[𝓝 0] fun x ↦ ‖x‖ ^ 3 := by
  have hm : IsLocalMax (fun y : ℝ ↦ -y^4) 0 := by
    apply Filter.Eventually.of_forall
    intro y
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, neg_nonpos]
    positivity
  simpa using MathlibExt.Analysis.Calculus.quadraticLossAtMax (by fun_prop) hm.fderiv_eq_zero
