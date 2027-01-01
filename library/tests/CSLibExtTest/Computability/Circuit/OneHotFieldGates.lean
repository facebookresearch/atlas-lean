/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Circuit.OneHotFieldGates
public meta import CSLibExt.Computability.Circuit.OneHotFieldGates

import Mathlib.Data.ZMod.Basic
open FieldGate
#guard wires (fun x y : ZMod 3 => x*y) (· == 2) (· == 2) 1
#guard !(wires (fun x y : ZMod 3 => x+y) (· == 2) (· == 2) 0)
example := simulate [Gate.mk (fun x y : Bool => x ^^ y) 0 0 1] (fun i => i==1)
