/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.TransversalGridQueryThirdColoringMargin
public meta import CSLibExt.Complexity.BooleanFunctions.TransversalGridQueryThirdColoringMargin

import Mathlib.Tactic
open GridRival Finset

example : (pairs ({(0,0),(1,1),(1,2)} : Finset (Fin 4 × Fin 4))).card = 2 := by decide

example : bill (fun x : Fin 4 × Fin 4 => if x=(0,1) then 2 else x.1) = 3 :=
  (attain (0 : Fin 4) 2 1 (by decide) (by decide)).1

private def exchanged (x : Fin 3 × Fin 3) := if x=(0,0) then 1 else if x=(1,1) then 0 else x.1
example : bill exchanged = 2 := by decide
