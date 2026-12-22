/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.AccessModel

/-!
# Wilber's interleave bound

Fix a reference tree in the binary search tree access model. Each node labels the requests to
keys of its subtree as left (the node itself or its left subtree) or right (its right subtree)
and counts the changes between consecutive labels. Wilber's interleave bound is the sum of
these counts over all nodes. The sources are credited in the docstring of `interleave_bound`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- For an ordered subtree, retain its requests in order and label them `false` (left
subtree or root) or `true` (right subtree). Repeated requests remain repeated. -/
def interleaveLabels {n : ℕ} (subtree : BinaryTree (Fin n))
    (requests : List (Fin n)) : List Bool :=
  match subtree with
  | .nil => []
  | .node key left right =>
      (requests.filter (contains · (.node key left right))).map (contains · right)

/-- The number of changes between consecutive labels in a node's restricted sequence. -/
def interleaveAlternations {n : ℕ} (subtree : BinaryTree (Fin n))
    (requests : List (Fin n)) : ℕ :=
  let labels := interleaveLabels subtree requests
  (labels.zip labels.tail).countP (fun pair => pair.1 != pair.2)

/-- Sum the alternation counts once per node of the fixed reference tree. -/
def interleaveSum {n : ℕ} (requests : List (Fin n)) : BinaryTree (Fin n) → ℕ
  | .nil => 0
  | .node key left right =>
      interleaveAlternations (.node key left right) requests +
        interleaveSum requests left + interleaveSum requests right

/-- **Wilber's interleave (alternation) bound.** Fix a static strict BST `reference`
containing all `n > 0` keys. As in the access model, `Fin n` represents the keys `1, …, n`
by `i ↦ i.val + 1`. For every finite request sequence, restrict it at each node to that
node's subtree, preserving order and multiplicity. Label an access left if it is in the
left subtree or equals the node, and right if it is in the right subtree. The interleave
bound is the sum, over all nodes, of the numbers of consecutive unequal labels.

Sources: Robert Wilber, *Lower Bounds for Accessing Binary Search Trees with Rotations*,
SIAM Journal on Computing 18(1) (1989), FOCS (1986); Erik D. Demaine, Dion Harmon,
John Iacono and Mihai Pătraşcu, *Dynamic Optimality—Almost*, SIAM Journal on Computing
37(1) (2007), FOCS (2004). -/
def interleave_bound {n : ℕ} (reference : Tree n) :
    { bound : List (Fin n) → ℕ //
      ∀ requests, bound requests = interleaveSum requests reference.tree } :=
  ⟨fun requests => interleaveSum requests reference.tree, fun _ => rfl⟩

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
