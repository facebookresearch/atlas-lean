/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.YuleExternalBranches
import Mathlib.Tactic.NormNum

open WantedExt.Biology.SpeciationCountsWanted
open WantedExt.Biology.YuleExternalBranchesWanted

-- Splitting the leftmost leaf repeatedly gives a caterpillar.
example : externalLengths 4 (yuleTree 4 fun _ => 0) = [3, 2, 1] := by
  have ht : yuleTree 4 (fun _ => 0) = .node 1 (.node 2 (.node 3 .nil .nil) .nil) .nil := by
    rw [yuleTree_eq]
    change splitLeaf 3 0 (splitLeaf 2 0 (splitLeaf 1 0 .nil)) = _
    simp [splitLeaf_nil, splitLeaf_node, BinaryTree.numLeaves]
  rw [ht, externalLengths]
  simp only [lineage_node, lineage_nil, BinaryTree.numLeaves]
  decide

-- Splitting both children of the root gives the balanced history.
example : externalLengths 4 (yuleTree 4 fun e => if e.val = 2 then 2 else 0) = [2, 1] := by
  have ht : yuleTree 4 (fun e => if e.val = 2 then 2 else 0) =
      .node 1 (.node 2 .nil .nil) (.node 3 .nil .nil) := by
    rw [yuleTree_eq]
    change splitLeaf 3 2 (splitLeaf 2 0 (splitLeaf 1 0 .nil)) = _
    simp [splitLeaf_nil, splitLeaf_node, BinaryTree.numLeaves]
  rw [ht, externalLengths]
  simp only [lineage_node, lineage_nil, BinaryTree.numLeaves]
  decide

example (h : SplitHistory 3) : externalLengths 3 (yuleTree 3 h) = [2, 1] := by
  have ht : yuleTree 3 h = splitLeaf 2 (h ⟨1, by decide⟩) (.node 1 .nil .nil) := by
    rw [yuleTree_eq]
    change splitLeaf 2 _ (splitLeaf 1 _ .nil) = _
    rw [splitLeaf_nil]
  rw [ht, splitLeaf_node]
  split <;> rw [splitLeaf_nil, externalLengths] <;>
    simp only [lineage_node, lineage_nil, BinaryTree.numLeaves] <;> decide

example : yuleProb 4 (fun h => [3] <+: externalLengths 4 (yuleTree 4 h)) = 2 / 3 := by
  rw [(longest_external_branch_law 4 (by decide)).2.2.1 3 (by decide) (by decide)]
  norm_num [Nat.factorial]

example : yuleProb 4 (fun h => ∀ a ∈ externalLengths 4 (yuleTree 4 h), a ≤ 2) = 1 / 3 := by
  rw [(longest_external_branch_law 4 (by decide)).2.1 2 (by decide) (by decide)]
  norm_num [Nat.factorial]

example : yuleProb 4 (fun h => [2] <+: externalLengths 4 (yuleTree 4 h)) = 1 / 3 := by
  rw [(longest_external_branch_law 4 (by decide)).2.2.1 2 (by decide) (by decide)]
  norm_num [Nat.factorial]

#print axioms externalLengths
#print axioms yuleProb
#print axioms longest_external_branch_law
