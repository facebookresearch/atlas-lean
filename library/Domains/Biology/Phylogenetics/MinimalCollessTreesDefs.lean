/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount

/-!
# Pending subtrees of a planar binary tree

The pending subtrees of a planar rooted binary tree, one for each of its vertices: the subtree
made of the vertex and everything below it. They give the internal vertices of a tree, with their
two children, and its rooted subtrees, read off one of its planar drawings. The planar trees are
`PlaneTree` of `library/MathlibExt/Combinatorics/Enumerative/RootedBinaryTreeCount.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.Phylogenetics.MinimalCollessTrees

open MathlibExt.Biology.Phylogenetics.TreeCount

/-- **Pending subtrees of a planar tree.** The multiset with one entry for each vertex $v$ of a
planar rooted binary tree: the subtree made of $v$ and everything below it. The whole tree is the
entry of its root, and a leaf is its own only pending subtree.

Source: introduced here, for the rooted subtrees and internal vertices of the characterization
on the repository page `characterization-of-minimal-colless-trees.md` in the folder
`tree-balance-indices/` of `graph/roadmap/Biology/phylogenetics/tree-shape-and-balance/`. -/
def pendingSubtrees {α : Type*} : PlaneTree α → Multiset (PlaneTree α)
  | .leaf a => {.leaf a}
  | .node l r => .node l r ::ₘ (pendingSubtrees l + pendingSubtrees r)

end Domains.Biology.Phylogenetics.MinimalCollessTrees
