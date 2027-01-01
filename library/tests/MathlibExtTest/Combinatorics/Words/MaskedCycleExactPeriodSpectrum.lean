/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.MaskedCycleExactPeriodSpectrum
public meta import MathlibExt.Combinatorics.Words.MaskedCycleExactPeriodSpectrum

open MaskedPeriod
private def swapSites := Equiv.swap false true
example : turn swapSites id false=true := rfl
example : turn swapSites (turn swapSites id) false=false := rfl
example : ¬Function.IsPeriodicPt (turn swapSites) 1 id := by
  intro h; have e := congrFun h false; contradiction

private def menu (i : Bool) : Finset Bool := if i then {true} else Finset.univ
example : ((Fintype.piFinset menu).filter (fun w => w true=w false)).card=1 := by decide
example : ((Fintype.piFinset menu).filter (fun w => w true≠w false)).card=1 := by decide
