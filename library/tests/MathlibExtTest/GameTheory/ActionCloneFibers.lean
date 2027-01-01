/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ActionCloneFibers
import Mathlib.Tactic

open MathlibExt.GameTheory.ActionCloneFibers

example : aggregate (fun _ : Bool => ()) (fun x => if x then 1 / 3 else 2 / 3) () = 1 := by
  norm_num [aggregate, MathlibExt.Probability.FiniteConditioning.cellMass, Finset.sum_filter]
example : BestReplies (fun _ : Unit => 1) (fun _ : Unit => 1) (fun _ _ => 3) (fun _ _ => -2) := by
  constructor <;> intro i <;> norm_num
