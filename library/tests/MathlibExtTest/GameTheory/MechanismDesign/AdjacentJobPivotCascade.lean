/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AdjacentJobPivotCascade
import Mathlib.Tactic

open MathlibExt.GameTheory.AdjacentJobPivotCascade

example : welfare 2 (fun _ => 1) 3 (fun i => decide (i=0))=4 := by
  norm_num [welfare, Finset.sum_range_succ]
