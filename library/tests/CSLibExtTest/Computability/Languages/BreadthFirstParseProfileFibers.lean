/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.BreadthFirstParseProfileFibers
public meta import CSLibExt.Computability.Languages.BreadthFirstParseProfileFibers

open LevelParse TreeFrontier
#guard ways 1 [1,1,1] == 4
#guard ways 1 [1,2,0] == 1
#guard ways 1 [0,1] == 0
#guard ways 0 [] == 1
example : ¬Realizes [] (fun _ : Fin 1 => Shape.fork .leaf .leaf) := by
  intro h; cases h 0
example : Realizes [] (fun _ : Fin 3 => Shape.leaf) := fun _ => rfl
