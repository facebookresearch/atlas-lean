/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.WeightedIntervalPivotOdds
public meta import CSLibExt.Algorithms.Lean.Probability.WeightedIntervalPivotOdds

import Mathlib.Tactic.NormNum

open TicketPivot
example : Matches (fun i j : Bool => i=j) (fun _ => 1) (fun i => if i then 3 else 1) := by
  rintro i _ rfl; cases i <;> norm_num
