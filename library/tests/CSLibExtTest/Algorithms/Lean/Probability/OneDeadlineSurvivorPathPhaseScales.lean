/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.OneDeadlineSurvivorPathPhaseScales
public meta import CSLibExt.Algorithms.Lean.Probability.OneDeadlineSurvivorPathPhaseScales

import Mathlib.Tactic
open SurvivorPhase

private def rate (x : Bool) : ℚ := if x then 2 else 1
example : ¬flat (fun _ _ : Bool => True) rate 2 := by
  intro ok
  have left : Trip (fun _ _ : Bool => True) rate 2 false true (1*(1*1)) := by
    exact Trip.go (x:=false) trivial (Trip.go (x:=false) trivial (Trip.idle true))
  have right : Trip (fun _ _ : Bool => True) rate 2 false true (1*(2*1)) :=
    Trip.go trivial (Trip.go trivial (Trip.idle true) (x:=true))
  have e:=ok _ _ _ _ _ left right; norm_num at e
