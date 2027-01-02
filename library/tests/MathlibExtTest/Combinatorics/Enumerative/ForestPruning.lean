/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ForestPruning

/-! # Boundary checks for parallel chain pruning on `BinaryTree Unit` -/

namespace MathlibExtTest.Combinatorics.Enumerative.ForestPruning

private def leaf : BinaryTree Unit := .node () .nil .nil
private def fork : BinaryTree Unit := .node () (.node () .nil leaf) .nil

-- A single chain of any length takes one pruning round; two sibling leaves also take one
-- round, while their parent survives and requires a second round.
example : leaf.isChain = true := rfl
example : fork.isChain = false := rfl
example : (BinaryTree.node () (.node () leaf .nil) .nil).pruningOrder = 1 := by decide +kernel
example : (BinaryTree.node () .nil leaf).pruningOrder = 1 := by decide +kernel
example : fork.prune = leaf := rfl
example : fork.pruningOrder = 2 := by decide +kernel

-- In a chain above a fork, the upper unary vertices survive the first pruning round.
example : (BinaryTree.node () fork .nil).prune = .node () leaf .nil := rfl
example : (BinaryTree.node () fork .nil).pruningOrder = 2 := by decide +kernel

end MathlibExtTest.Combinatorics.Enumerative.ForestPruning
