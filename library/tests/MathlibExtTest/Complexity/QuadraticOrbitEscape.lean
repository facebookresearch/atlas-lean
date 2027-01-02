/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.QuadraticOrbitEscape
public meta import MathlibExt.Complexity.QuadraticOrbitEscape

import Mathlib.Tactic

open MathlibExt.Analysis.MandelbrotWanted.ComplexAnalysis.MandelbrotProblem (Tc)
open QuadraticEscape
example : (Tc (-2))^[4] 0 = 2 := by norm_num [Function.iterate_succ_apply', Tc]
example : (Tc 1)^[3] 0 = 5 := by norm_num [Function.iterate_succ_apply', Tc]
example : ∀ B : ℝ, ∃ k, B < ‖(Tc (1:ℂ))^[k] 0‖ :=
  (unbounded_iff _).2 ⟨3,by norm_num [Function.iterate_succ_apply', Tc]⟩
