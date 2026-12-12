/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.RingTapeCheckpointWindingSpectrum
public meta import CSLibExt.Computability.Machines.RingTapeCheckpointWindingSpectrum

import Mathlib.Tactic

open RingWind
#guard EqualReturns.height [true,false,true,true] == 2
example : Fits 3 (3,0) 1 := ⟨[true,true,true],rfl,rfl⟩
example : Fits 3 (3,0) (-1) := ⟨[false,false,false],rfl,rfl⟩

example : ¬Fits 3 (3,0) 0 := by
  intro f; have t := ((spectrum 3 (by decide) []).1 _ _).1 f; norm_num at t
example : Total 3 [(3,0),(3,0)] 0 :=
  .cons (x:=1) (y:=-1) ⟨[true,true,true],rfl,rfl⟩
    (.cons (x:=-1) (y:=0) ⟨[false,false,false],rfl,rfl⟩ .nil)
