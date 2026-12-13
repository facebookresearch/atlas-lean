/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ThreeRaisedLeafRegisterTomography
public meta import CSLibExt.Computability.Languages.ThreeRaisedLeafRegisterTomography

open RankTomography BinaryTree

private abbrev L : BinaryTree Unit := .nil
private def d (i : ℕ) := if i = 2 then 5 else 4
example : reading d (.node () (.node () L L) L) 0 = 6 := by decide
example : reading d (.node () L (.node () L L)) 0 = 5 := by decide
