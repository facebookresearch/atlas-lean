/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.StackCappedParseOrientationCost
public meta import CSLibExt.Computability.Languages.StackCappedParseOrientationCost

open StackCap BinaryTree
private def t := node 7 nil (node 3 nil nil)
#guard best t 2 == some 7
#guard best t 3 == some 0
#guard best t 1 == none
#guard best nil 0 == none
#guard best (node 0 nil (node 3 nil nil)) 2 == some 0
example : ∃ p : Plan t,(profile p).1≤2 ∧ (profile p).2≤7 :=
  (optimum _ _ _).2 ⟨7,by decide,le_rfl⟩
