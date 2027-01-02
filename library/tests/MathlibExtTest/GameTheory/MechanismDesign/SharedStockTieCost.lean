/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SharedStockTieCost
import Mathlib.Tactic

open MathlibExt.GameTheory.SharedStockTieCost

example : loss (fun i : Fin 2 => (i.val : ℝ)) 0 {1}=1 := by norm_num [loss, Fin.sum_univ_two]
