/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.PrunedLeafLossNormalizationKernel
public meta import CSLibExt.Computability.Languages.PrunedLeafLossNormalizationKernel

import Mathlib.Tactic
open Finset PruneKernel
private def tree : Fin 3 → Finset Bool := ![{false,true},{false},{true}]
example : kids tree 0 = {1,2} := by decide
example : ∀ b, loss tree (fun j => if j=0 then (1:ℚ) else -1) b=0 := by
  intro b; cases b <;> norm_num [loss,tree,Fin.sum_univ_succ]
example : ([] ++ [false] : List Bool) <+: [false,true,false] := by decide
example : (([true,false] : List Bool) ++ [true]).length-
    ([true,true] : List Bool).length=1 := by decide
