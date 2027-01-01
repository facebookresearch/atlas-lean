/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PriorityOfferSwapSales
import Mathlib.Tactic

open MathlibExt.GameTheory.PriorityOfferSwapSales

example : quote (fun i : ℕ => (i : ℝ)) (fun _ => 1) {1} 1 2=1 := by
  have h : ({1} : Finset ℕ).powerset={∅,{1}} := by decide
  norm_num [quote, h]
