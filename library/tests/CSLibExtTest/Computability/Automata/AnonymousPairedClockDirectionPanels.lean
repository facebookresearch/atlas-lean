/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.AnonymousPairedClockDirectionPanels
public meta import CSLibExt.Computability.Automata.AnonymousPairedClockDirectionPanels

open ClockPanel
private def direction (i : Nat) := decide (2≤i)
#guard score direction [0,1,2,3] == 0 && score direction [0,2,1,3] == 2
#guard score (fun j : Nat => j==2) [0,1,2,3] == score (fun j : Nat => j==3) [0,1,2,3]
