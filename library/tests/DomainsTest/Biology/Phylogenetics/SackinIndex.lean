/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.SackinIndex

open WantedExt.Biology.SackinIndexWanted

namespace DomainsTest.Biology.Phylogenetics.SackinIndex

#check @sackinIndex

-- The singleton tree: one vertex, no edges, its root the only leaf.
noncomputable def singletonTree : RootedTreeRep where
  vertexCount := 1
  graph := ⊥
  root := 0
  isTree := SimpleGraph.IsTree.of_subsingleton
  noUnary := fun _ => Or.inl (by simp [children])

-- The singleton tree has Sackin index zero: its only leaf is the root, at depth zero.
example : sackinIndex.1 (Quotient.mk rootedTreeSetoid singletonTree) = 0 := by
  rw [sackinIndex.2]
  refine Finset.sum_eq_zero fun x _ => ?_
  have hx : x = singletonTree.root :=
    Fin.ext (by have := x.isLt; simp only [singletonTree] at this ⊢; omega)
  rw [hx]
  exact SimpleGraph.dist_self

-- On a representative, the index is the sum of leaf depths.
example (T : RootedTreeRep) :
    sackinIndex.1 (Quotient.mk rootedTreeSetoid T) = ∑ x ∈ leaves T, depth T x :=
  sackinIndex.2 T

end DomainsTest.Biology.Phylogenetics.SackinIndex
