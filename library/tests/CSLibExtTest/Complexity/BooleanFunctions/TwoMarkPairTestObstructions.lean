/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.TwoMarkPairTestObstructions
public meta import CSLibExt.Complexity.BooleanFunctions.TwoMarkPairTestObstructions

open MarkEdges Finset
example : Same (fun a b : Nat => a+b=1) {0,2} {1,2} := by
  intro a b e; simp only [mem_insert,mem_singleton]; omega
