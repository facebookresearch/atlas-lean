/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.YuleSplitHistoryDefs

open WantedExt.Biology.SpeciationCountsWanted

example : Fintype.card (SplitHistory 4) = 6 := by decide

example (h : SplitHistory 1) : yuleTree 1 h = .nil := by rw [yuleTree_eq]; rfl

example (h : SplitHistory 2) : yuleTree 2 h = .node 1 .nil .nil := by
  rw [yuleTree_eq]
  exact splitLeaf_nil 1 _

example : lineage (splitLeaf 2 1 (.node 1 .nil .nil)) 2 = [1, 2] := by
  simp [splitLeaf_node, splitLeaf_nil, lineage_node, lineage_nil, BinaryTree.numLeaves]

#print axioms SplitHistory
#print axioms splitLeaf
#print axioms yuleTree
#print axioms lineage
#print axioms splitLeaf_nil
#print axioms splitLeaf_node
#print axioms yuleTree_eq
#print axioms lineage_nil
#print axioms lineage_node
