/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.SpeedLimitedTapeWindow
public meta import CSLibExt.Computability.Machines.SpeedLimitedTapeWindow

open WindowTrack
private def point (i : Bool) : Int := if i then 8 else 0
private def tm (i : Bool) : Int := if i then 2 else 0
#guard need tm point point 3 == 2
#guard need tm point point 4 == 0
#guard need (fun _ : Bool => 0) point point 5 == 8
