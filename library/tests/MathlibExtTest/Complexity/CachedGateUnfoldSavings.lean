/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.CachedGateUnfoldSavings
public meta import MathlibExt.Complexity.CachedGateUnfoldSavings

open ProbeCache BinaryTree
private def t : BinaryTree Nat := node 1 (node 2 nil nil) (node 2 nil nil)
#guard work ∅ t == 3
#guard gain ∅ 2 t == 2
#guard gain {1} 2 t == 0
