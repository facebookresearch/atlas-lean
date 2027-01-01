/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.AbortingChoiceRuleFullRange
public meta import CSLibExt.Algorithms.Lean.Probability.AbortingChoiceRuleFullRange

import Mathlib.Tactic
open ReturnRange Finset
example (p : Unit → unitInterval) :
    draw p [()] (fun S => if () ∈ S then 1 else 0) ∅ = (p () : ℝ) := by simp [draw]
private noncomputable def half : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
example : draw (fun _ : Bool => half) [false,true]
    (fun S => if false ∈ S then (if true ∈ S then 1/2 else 1) else 0) ∅=3/8 := by
  norm_num [draw,half]
