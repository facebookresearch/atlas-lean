/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.StochasticRowEnergyDefect
public meta import MathlibExt.Complexity.StochasticRowEnergyDefect

import Mathlib.Tactic
private noncomputable def a (_ _ : Bool) : ℝ := 1/2
example : dotProduct (a true) (fun b => if b then 2 else 0) = 1 := by
  norm_num [dotProduct, a, Fintype.sum_bool]
example : dotProduct (fun j : Bool => if false = j then (1 : ℝ) else 0) (fun _ => 7) = 7 := by
  norm_num [dotProduct, Fintype.sum_bool]
