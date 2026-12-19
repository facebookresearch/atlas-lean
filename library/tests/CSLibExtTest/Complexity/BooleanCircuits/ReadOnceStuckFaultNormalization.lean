/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanCircuits.ReadOnceStuckFaultNormalization
public meta import CSLibExt.Complexity.BooleanCircuits.ReadOnceStuckFaultNormalization

open StuckNorm
private def t : Tree := .gate false (.gate false .pin .pin) .pin
#guard norm t ([false,true],false) == ([],false)
#guard norm t ([false,true],true) == ([false,true],true)
#guard 2*leaves t == 6

example : faulty t ([false,true],false)=faulty t ([],false) :=
  ((classify t).1 _ _ (by trivial) (by trivial)).2 rfl
example : faulty t ([false,true],true)≠faulty t ([false,false],true) := by
  intro h; have eq := ((classify t).1 _ _ (by trivial) (by trivial)).1 h; contradiction
