/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.DeadlineUnaryRedirectPacking
public meta import CSLibExt.Computability.Automata.DeadlineUnaryRedirectPacking

import Mathlib.Tactic
open ResetPack
example : window (fun x : Nat => x-1) 5 3={3,4,5} := by decide
