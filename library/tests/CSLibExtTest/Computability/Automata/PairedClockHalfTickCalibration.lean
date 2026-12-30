/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.PairedClockHalfTickCalibration
public meta import CSLibExt.Computability.Automata.PairedClockHalfTickCalibration

open HalfTick
example : action (2 : ZMod 5) (action 2 (false,4))=(false,0) := by decide
