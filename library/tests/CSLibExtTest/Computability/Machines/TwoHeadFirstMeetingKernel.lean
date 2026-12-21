/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TwoHeadFirstMeetingKernel
public meta import CSLibExt.Computability.Machines.TwoHeadFirstMeetingKernel

open MeetingKernel
private def left (_ : Nat) (i j : Bool) := if i=j then 0 else 1
private def still (_ : Nat) (i j : Bool) := if i=j then 1 else 0
#guard first left still false true 1 true == 1
#guard first left still false true 3 true == 0
private def free (_ : Nat) (_ _ : Bool) := 1
#guard kernel free 0 false 2 true == 2
#guard first free free false true 1 false == 1
#guard first free free false true 2 true == 2
#guard first free free false false 0 false == 1
