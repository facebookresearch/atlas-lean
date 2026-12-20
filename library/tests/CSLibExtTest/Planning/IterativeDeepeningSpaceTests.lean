/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.IterativeDeepeningSpace

/-! Tests of peak space on the binary tree numbered in breadth-first order from zero. -/

namespace Cslib.Planning.DeterministicSearch.IterativeDeepening

private abbrev tree (target : Nat) : Problem Nat :=
  Problem.mk 0 (fun _ => Fin 2) (fun s a => 2 * s + 1 + a.val) (· = target)
    (fun _ => inferInstance) (fun _ _ => 0)

private abbrev children (target s : Nat) : FinEnum ((tree target).Action s) := FinEnum.fin

-- A root goal ends the search without allocating slots for its two children.
example : peakNodes (tree 0) (children 0) 3 = 1 := by rfl

-- The first child succeeds. Its pending sibling occupies a slot but is never entered.
example : passPeak (tree 1) (children 1) 3 0 = 3 := by rfl

-- A single deep pass visits the entire left subtree before finding the right child.
-- Iterative deepening stops at limit one instead.
example : passPeak (tree 2) (children 2) 3 0 = 7 := by rfl
example : peakNodes (tree 2) (children 2) 3 = 3 := by rfl

-- Exhaustion through limit two: three path nodes and two pending siblings, not eleven nodes.
example : peakNodes (tree 7) (children 7) 2 = 5 := by rfl

end Cslib.Planning.DeterministicSearch.IterativeDeepening
