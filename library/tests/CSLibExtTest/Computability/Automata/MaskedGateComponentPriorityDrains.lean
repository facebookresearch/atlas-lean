/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.MaskedGateComponentPriorityDrains
public meta import CSLibExt.Computability.Automata.MaskedGateComponentPriorityDrains

import Mathlib.Tactic
open MaskedDrain

example : run (fun _ _ : Fin 3 => true) (attempt [(2,1)] 1 0) 2 = 0 := by decide
example : run (fun a b : Fin 3 => a != 2 && b != 2) (attempt [(2,1)] 1 0) 2 = 2 := by decide
