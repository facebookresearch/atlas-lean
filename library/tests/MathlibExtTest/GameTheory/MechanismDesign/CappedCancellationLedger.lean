/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CappedCancellationLedger
import Mathlib.Tactic

open MathlibExt.GameTheory.CappedCancellationLedger

example : extra 1 2 3 (fun i => if i=0 then 1 / 4 else 3 / 4) 3=3 / 4 := by
  norm_num [extra, Finset.sum_range_succ]
