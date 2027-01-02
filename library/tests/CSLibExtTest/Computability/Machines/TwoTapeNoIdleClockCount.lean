/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.TwoTapeNoIdleClockCount
public meta import CSLibExt.Computability.Machines.TwoTapeNoIdleClockCount

open HeadClock
example : Nat.card (Clocks 3 2 2)=6 := by rw [(clocks ..).1]; decide
example : ¬ Nonempty (Clocks 5 2 2) := by rw [(clocks ..).2.1]; decide
example : Nat.card (Clocks 0 0 0)=1 := by rw [(clocks ..).1]; decide
