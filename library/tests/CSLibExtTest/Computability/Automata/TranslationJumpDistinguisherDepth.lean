/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.TranslationJumpDistinguisherDepth
public meta import CSLibExt.Computability.Automata.TranslationJumpDistinguisherDepth

import Mathlib.Data.ZMod.Basic
open JumpIndex
#guard run id (fun (_ : Unit) (z : ℤ) => 2*z) [(3,())] 1 4 == 15

private def bit (x : ZMod 4) := x.val%2
private def halve (_ : Unit) (x : ZMod 4) : ZMod 4 := (x.val/2 : Nat)
example : (∀ s : ZMod 4,run bit halve [] s 0=run bit halve [] s 2) ∧
    run bit halve [(0,())] 0 0≠run bit halve [(0,())] 0 2 := by decide
