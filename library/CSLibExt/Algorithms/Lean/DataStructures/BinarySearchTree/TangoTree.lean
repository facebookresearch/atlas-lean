/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.AccessModel
public import CSLibExt.Algorithms.Lean.DataStructures.RedBlackTree
public import MathlibExt.ComputerScience.PreferredPaths

/-!
# Tango trees

Fix a reference tree `P` on the keys `Fin n` and an access history. A tango tree represents
each preferred path of `P`
(`Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths.IsPreferredPath`) by an auxiliary tree:
a valid red-black tree (`Cslib.Algorithms.Lean.RedBlackTree.Valid`) on the keys of the path,
whose nodes also store the depth of their key in `P` and the least and greatest such depth in
their subtree. The auxiliary trees are linked into one binary search tree on all keys
(`Cslib.Algorithms.Lean.BinarySearchTree.AccessModel.Tree`): the auxiliary tree of a path hangs
below the auxiliary tree of its parent path, the path through the parent in `P` of its first
node. The place where a hanging auxiliary tree is attached is not stored separately: the
search-tree order of all keys fixes it.

## Main definitions

* `Cslib.Algorithms.Lean.BinarySearchTree.TangoTree.Entry`: a key with its depth and the least
  and greatest depth in its subtree.
* `Cslib.Algorithms.Lean.BinarySearchTree.TangoTree.IsAugmented` and
  `Cslib.Algorithms.Lean.BinarySearchTree.TangoTree.IsAuxiliaryTree`: auxiliary trees of paths.
* `Cslib.Algorithms.Lean.BinarySearchTree.TangoTree.Node`,
  `Cslib.Algorithms.Lean.BinarySearchTree.TangoTree.auxTreeAt` and
  `Cslib.Algorithms.Lean.BinarySearchTree.TangoTree.hangingAt`: nodes of the linked tree, the
  auxiliary tree at its root and the trees hanging below that auxiliary tree.
* `Cslib.Algorithms.Lean.BinarySearchTree.TangoTree.Represents`: a linked tree that represents
  a preferred path and every path below it.
* `Cslib.Algorithms.Lean.BinarySearchTree.TangoTree.IsTangoTree`: tango trees.

The access procedure, which cuts and joins auxiliary trees as preferred children change, is not
modelled in this module. So `Cslib.Algorithms.Lean.RedBlackTree.join` is not used: it acts on the
same red-black trees, but it splices one tree below the rightmost node of the other and keeps
every color, rather than concatenating with rebalancing, and only the access would need a join.
The preferred-path auxiliary trees of the link-cut trees
(`Cslib.Algorithms.Lean.LinkCutTree.SplayForest`) are not reused either: they are splay trees
ordered by depth and stored in a pointer heap, while the auxiliary trees here are red-black trees
ordered by key and augmented with depths.

Source: the repository page
[Tango trees](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/data-structures/b-trees-skip-lists-and-adaptive-trees/tango-trees-and-loglog-competitive-bsts/tango-tree.md),
which credits Erik D. Demaine, Dion Harmon, John Iacono and Mihai Pătraşcu,
*Dynamic Optimality—Almost*, SIAM Journal on Computing 37(1) (2007); FOCS (2004) (not read;
unverified).
-/

set_option autoImplicit false

public section

namespace Cslib.Algorithms.Lean.BinarySearchTree.TangoTree

open PreferredPaths

/-- **Entry of an auxiliary tree.** For a natural number $n$, an entry consists of one of the
$n$ keys, say $k$, and three natural numbers: the depth $d$ of $k$ in the reference tree, and
the least depth $d_{\min}$ and the greatest depth $d_{\max}$ stored in the subtree of the node
that holds the entry. The four fields are plain data; correct augmentation says when the three
depths are right.

Source: as defined on the repository page
[Tango trees](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/data-structures/b-trees-skip-lists-and-adaptive-trees/tango-trees-and-loglog-competitive-bsts/tango-tree.md),
which credits Erik D. Demaine, Dion Harmon, John Iacono and Mihai Pătraşcu,
*Dynamic Optimality—Almost*, SIAM Journal on Computing 37(1) (2007); FOCS (2004) (not read;
unverified). -/
structure Entry (n : ℕ) where
  /-- The key. -/
  key : Fin n
  /-- The depth of the key in the reference tree. -/
  depth : ℕ
  /-- The least depth stored in the subtree. -/
  minDepth : ℕ
  /-- The greatest depth stored in the subtree. -/
  maxDepth : ℕ

-- Entries are compared by their keys, so an auxiliary tree is a search tree on its keys.
instance instLTEntry {n : ℕ} : LT (Entry n) := ⟨fun a b => a.key < b.key⟩

theorem entry_lt_iff {n : ℕ} (a b : Entry n) : a < b ↔ a.key < b.key := by
  rw [show (a < b) = (a.key < b.key) from rfl]

/-- **Correctly augmented auxiliary tree.** Let $P$ be a reference tree on $n$ keys and let $A$
be a red-black tree of entries. Then $A$ is correctly augmented when, at every node of $A$ with
entry $(k, d, d_{\min}, d_{\max})$, the key $k$ occurs in $P$ at the end of a path of $d$ left
or right steps from the root, and $d_{\min}$ and $d_{\max}$ are the least and the greatest of the
depths stored in the subtree of $A$ rooted at that node. The definition does not require $P$
to be a reference tree; when it is, each key occurs in exactly one node, so $d$ is the depth of
$k$ in $P$.

Source: as defined on the repository page
[Tango trees](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/data-structures/b-trees-skip-lists-and-adaptive-trees/tango-trees-and-loglog-competitive-bsts/tango-tree.md),
which credits Erik D. Demaine, Dion Harmon, John Iacono and Mihai Pătraşcu,
*Dynamic Optimality—Almost*, SIAM Journal on Computing 37(1) (2007); FOCS (2004) (not read;
unverified). -/
def IsAugmented {n : ℕ} (P : BinaryTree (Fin n)) : RedBlackTree.Tree (Entry n) → Prop
  | .empty => True
  | .node color left entry right =>
      (∃ address, P.get (addressIndex address) = some entry.key ∧
        address.length = entry.depth) ∧
      IsLeast {d | ∃ e ∈ RedBlackTree.Tree.node color left entry right, e.depth = d}
        entry.minDepth ∧
      IsGreatest {d | ∃ e ∈ RedBlackTree.Tree.node color left entry right, e.depth = d}
        entry.maxDepth ∧
      IsAugmented P left ∧ IsAugmented P right

theorem isAugmented_empty {n : ℕ} (P : BinaryTree (Fin n)) : IsAugmented P .empty := by
  rw [IsAugmented]; trivial

theorem isAugmented_node {n : ℕ} (P : BinaryTree (Fin n)) (color : RedBlackTree.Color)
    (left : RedBlackTree.Tree (Entry n)) (entry : Entry n) (right : RedBlackTree.Tree (Entry n)) :
    IsAugmented P (.node color left entry right) ↔
      (∃ address, P.get (addressIndex address) = some entry.key ∧
        address.length = entry.depth) ∧
      IsLeast {d | ∃ e ∈ RedBlackTree.Tree.node color left entry right, e.depth = d}
        entry.minDepth ∧
      IsGreatest {d | ∃ e ∈ RedBlackTree.Tree.node color left entry right, e.depth = d}
        entry.maxDepth ∧
      IsAugmented P left ∧ IsAugmented P right := by
  rw [IsAugmented]

/-- **Auxiliary tree of a path.** Let $P$ be a reference tree on $n$ keys and let $Q$ be a list of
nodes of $P$, each node given by its path of left and right steps from the root. An auxiliary
tree of $Q$ is a red-black tree $A$ of entries with three properties. First, $A$ is a valid
red-black tree when entries are compared by their keys: it is ordered, no red node has a red
child, every path from the root to a leaf has the same number of black nodes, and the root is
black. Second, the keys of $A$ are exactly the keys of $P$ at the nodes of $Q$. Third, $A$ is
correctly augmented. The definition does not require $Q$ to be a preferred path.

Source: as defined on the repository page
[Tango trees](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/data-structures/b-trees-skip-lists-and-adaptive-trees/tango-trees-and-loglog-competitive-bsts/tango-tree.md),
which credits Erik D. Demaine, Dion Harmon, John Iacono and Mihai Pătraşcu,
*Dynamic Optimality—Almost*, SIAM Journal on Computing 37(1) (2007); FOCS (2004) (not read;
unverified). -/
def IsAuxiliaryTree {n : ℕ} (P : BinaryTree (Fin n)) (path : List (List Bool))
    (A : RedBlackTree.Tree (Entry n)) : Prop :=
  RedBlackTree.Valid A ∧
    (∀ key, (∃ e ∈ A, e.key = key) ↔
      ∃ address ∈ path, P.get (addressIndex address) = some key) ∧
    IsAugmented P A

theorem isAuxiliaryTree_iff {n : ℕ} (P : BinaryTree (Fin n)) (path : List (List Bool))
    (A : RedBlackTree.Tree (Entry n)) :
    IsAuxiliaryTree P path A ↔
      RedBlackTree.Valid A ∧
        (∀ key, (∃ e ∈ A, e.key = key) ↔
          ∃ address ∈ path, P.get (addressIndex address) = some key) ∧
        IsAugmented P A := by
  rw [IsAuxiliaryTree]

/-- **Node of a tango tree.** For a natural number $n$, a node of a tango tree carries a color,
red or black, and an entry, both taken from the auxiliary tree that contains the node, and a
mark $b$, true or false, where $b$ is true exactly when the node is the root of its auxiliary
tree. The mark is introduced here: it records where one auxiliary tree ends and the next one
begins inside the linked tree.

Source: as defined on the repository page
[Tango trees](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/data-structures/b-trees-skip-lists-and-adaptive-trees/tango-trees-and-loglog-competitive-bsts/tango-tree.md),
which credits Erik D. Demaine, Dion Harmon, John Iacono and Mihai Pătraşcu,
*Dynamic Optimality—Almost*, SIAM Journal on Computing 37(1) (2007); FOCS (2004) (not read;
unverified). -/
structure Node (n : ℕ) where
  /-- The color of the node in its auxiliary tree. -/
  color : RedBlackTree.Color
  /-- The entry of the node in its auxiliary tree. -/
  entry : Entry n
  /-- Whether the node is the root of its auxiliary tree. -/
  isAuxRoot : Bool

/-- **Auxiliary tree at the root of a linked tree.** Let $T$ be a binary tree of tango-tree
nodes and let $b$ be a flag, true or false. The red-black tree $\mathrm{aux}_b(T)$ is formed by
the nodes reached from the root of $T$ without entering a marked node, where the root itself
counts as unmarked when $b$ is true. Each such node keeps its color and its entry, and a marked
node below the root is replaced, together with its subtree, by the empty tree. For $b$ true,
$\mathrm{aux}_b(T)$ is the auxiliary tree that contains the root of $T$. The flag $b$ is
introduced here, so that the definition is a single recursion on $T$.

Source: as defined on the repository page
[Tango trees](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/data-structures/b-trees-skip-lists-and-adaptive-trees/tango-trees-and-loglog-competitive-bsts/tango-tree.md),
which credits Erik D. Demaine, Dion Harmon, John Iacono and Mihai Pătraşcu,
*Dynamic Optimality—Almost*, SIAM Journal on Computing 37(1) (2007); FOCS (2004) (not read;
unverified). -/
def auxTreeAt {n : ℕ} : Bool → BinaryTree (Node n) → RedBlackTree.Tree (Entry n)
  | _, .nil => .empty
  | atRoot, .node v left right =>
      if v.isAuxRoot && !atRoot then .empty
      else .node v.color (auxTreeAt false left) v.entry (auxTreeAt false right)

theorem auxTreeAt_nil {n : ℕ} (atRoot : Bool) :
    auxTreeAt atRoot (.nil : BinaryTree (Node n)) = .empty := by
  rw [auxTreeAt]

theorem auxTreeAt_node {n : ℕ} (atRoot : Bool) (v : Node n) (left right : BinaryTree (Node n)) :
    auxTreeAt atRoot (.node v left right) =
      if v.isAuxRoot && !atRoot then .empty
      else .node v.color (auxTreeAt false left) v.entry (auxTreeAt false right) := by
  rw [auxTreeAt]

/-- **Trees hanging below the auxiliary tree at the root.** Let $T$ be a binary tree of
tango-tree nodes and let $b$ be a flag, true or false. The list $\mathrm{hang}_b(T)$ consists,
from left to right, of the subtrees of $T$ rooted at the first marked nodes reached from the root
of $T$, where the root itself counts as unmarked when $b$ is true. For $b$ true, these are the
subtrees that hang below the auxiliary tree containing the root of $T$. The flag $b$ is
introduced here, as for the auxiliary tree at the root of a linked tree.

Source: as defined on the repository page
[Tango trees](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/data-structures/b-trees-skip-lists-and-adaptive-trees/tango-trees-and-loglog-competitive-bsts/tango-tree.md),
which credits Erik D. Demaine, Dion Harmon, John Iacono and Mihai Pătraşcu,
*Dynamic Optimality—Almost*, SIAM Journal on Computing 37(1) (2007); FOCS (2004) (not read;
unverified). -/
def hangingAt {n : ℕ} : Bool → BinaryTree (Node n) → List (BinaryTree (Node n))
  | _, .nil => []
  | atRoot, .node v left right =>
      if v.isAuxRoot && !atRoot then [.node v left right]
      else hangingAt false left ++ hangingAt false right

theorem hangingAt_nil {n : ℕ} (atRoot : Bool) :
    hangingAt atRoot (.nil : BinaryTree (Node n)) = [] := by
  rw [hangingAt]

theorem hangingAt_node {n : ℕ} (atRoot : Bool) (v : Node n) (left right : BinaryTree (Node n)) :
    hangingAt atRoot (.node v left right) =
      if v.isAuxRoot && !atRoot then [.node v left right]
      else hangingAt false left ++ hangingAt false right := by
  rw [hangingAt]

/-- **Child path.** Let $Q$ and $Q'$ be lists of nodes of a reference tree, each node given by its
path of left and right steps from the root. Then $Q'$ is a child path of $Q$ when the first node
of $Q'$ is a left or right child of a node of $Q$. For preferred paths, $Q$ is then the parent
path of $Q'$, the path through the parent of the first node of $Q'$; this reading of the page's
parent path is introduced here. The definition does not require $Q$ or $Q'$ to be preferred
paths.

Source: as defined on the repository page
[Tango trees](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/data-structures/b-trees-skip-lists-and-adaptive-trees/tango-trees-and-loglog-competitive-bsts/tango-tree.md),
which credits Erik D. Demaine, Dion Harmon, John Iacono and Mihai Pătraşcu,
*Dynamic Optimality—Almost*, SIAM Journal on Computing 37(1) (2007); FOCS (2004) (not read;
unverified). -/
def IsChildPath (path child : List (List Bool)) : Prop :=
  ∃ address ∈ path, ∃ direction : Bool, child.head? = some (address ++ [direction])

theorem isChildPath_iff (path child : List (List Bool)) :
    IsChildPath path child ↔
      ∃ address ∈ path, ∃ direction : Bool, child.head? = some (address ++ [direction]) := by
  rw [IsChildPath]

/-- **Representation of a preferred path and the paths below it.** Let $P$ be a reference tree on
$n$ keys, let $h$ be the list of accesses so far, oldest first, let $Q$ be a list of nodes of $P$
and let $T$ be a binary tree of tango-tree nodes. Then $T$ represents $Q$ after $h$ when $Q$ is a
preferred path after $h$, the auxiliary tree at the root of $T$ is an auxiliary tree of $Q$, and
there is an assignment $c$ of a list of nodes to each tree with two properties: every tree $S$
hanging below the auxiliary tree at the root of $T$ represents the child path $c(S)$ of $Q$ after
$h$, and every preferred child path of $Q$ after $h$ equals $c(S)$ for some such $S$. The
assignment $c$ is introduced here; it names the path that each hanging tree represents. The
definition does not require $P$ to be a reference tree.

Source: as defined on the repository page
[Tango trees](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/data-structures/b-trees-skip-lists-and-adaptive-trees/tango-trees-and-loglog-competitive-bsts/tango-tree.md),
which credits Erik D. Demaine, Dion Harmon, John Iacono and Mihai Pătraşcu,
*Dynamic Optimality—Almost*, SIAM Journal on Computing 37(1) (2007); FOCS (2004) (not read;
unverified). -/
inductive Represents {n : ℕ} (P : BinaryTree (Fin n)) (history : List (Fin n)) :
    List (List Bool) → BinaryTree (Node n) → Prop
  | intro {path : List (List Bool)} {T : BinaryTree (Node n)}
      (childOf : BinaryTree (Node n) → List (List Bool)) :
      IsPreferredPath P history path →
      IsAuxiliaryTree P path (auxTreeAt true T) →
      (∀ S ∈ hangingAt true T, IsChildPath path (childOf S)) →
      (∀ S ∈ hangingAt true T, Represents P history (childOf S) S) →
      (∀ child, IsPreferredPath P history child → IsChildPath path child →
        ∃ S ∈ hangingAt true T, childOf S = child) →
      Represents P history path T

/-- **Tango tree.** Let $P$ be a reference tree on $n$ keys and let $h$ be the list of accesses so
far, oldest first. A binary tree $T$ of tango-tree nodes is a tango tree for $P$ after $h$ when
its keys form a binary search tree that contains each of the $n$ keys exactly once (so
$n > 0$), its root is marked as the root of an auxiliary tree, and $T$ represents, after $h$,
the preferred path through the root of $P$. The definition does not require $P$ to be a
reference tree.

Source: as defined on the repository page
[Tango trees](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/data-structures/b-trees-skip-lists-and-adaptive-trees/tango-trees-and-loglog-competitive-bsts/tango-tree.md),
which credits Erik D. Demaine, Dion Harmon, John Iacono and Mihai Pătraşcu,
*Dynamic Optimality—Almost*, SIAM Journal on Computing 37(1) (2007); FOCS (2004) (not read;
unverified). -/
def IsTangoTree {n : ℕ} (P : BinaryTree (Fin n)) (history : List (Fin n))
    (T : BinaryTree (Node n)) : Prop :=
  (∃ bst : AccessModel.Tree n, bst.tree = T.map fun v => v.entry.key) ∧
    (∃ v left right, T = .node v left right ∧ v.isAuxRoot = true) ∧
    ∃ path : List (List Bool), [] ∈ path ∧ Represents P history path T

theorem isTangoTree_iff {n : ℕ} (P : BinaryTree (Fin n)) (history : List (Fin n))
    (T : BinaryTree (Node n)) :
    IsTangoTree P history T ↔
      (∃ bst : AccessModel.Tree n, bst.tree = T.map fun v => v.entry.key) ∧
        (∃ v left right, T = .node v left right ∧ v.isAuxRoot = true) ∧
        ∃ path : List (List Bool), [] ∈ path ∧ Represents P history path T := by
  rw [IsTangoTree]

end Cslib.Algorithms.Lean.BinarySearchTree.TangoTree
