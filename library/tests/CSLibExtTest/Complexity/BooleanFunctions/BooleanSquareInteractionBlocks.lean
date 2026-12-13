/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.BooleanSquareInteractionBlocks
public meta import CSLibExt.Complexity.BooleanFunctions.BooleanSquareInteractionBlocks

open SquareBlocks
example : ¬interaction (fun _ : Finset Bool => (0 : ZMod 2)) true false := by
  rintro ⟨S,_,_,h⟩; exact h rfl
