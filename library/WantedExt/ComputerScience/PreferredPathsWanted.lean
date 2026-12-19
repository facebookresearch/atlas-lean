/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Tree.Get
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Basic

set_option autoImplicit false

@[expose] public section

namespace Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths

/-- The path code of the node at a root-to-node address (`false` = left, `true` = right): the root
has code 1, and an address whose first step is left (right), followed by an address `a`, has code
`2c` (`2c + 1`), where `c` is the code of `a`. -/
def addressIndex : List Bool → PosNum
  | [] => .one
  | false :: address => .bit0 (addressIndex address)
  | true :: address => .bit1 (addressIndex address)

/-- The breadth-first index of the node at an address: the root is 1, and the left and right
children of the node with index `i` have indices `2i` and `2i + 1`. -/
def heapIndex (address : List Bool) : ℕ :=
  address.foldl (fun i right => 2 * i + if right then 1 else 0) 1

/-- Keys in the subtree rooted at an address, including its root. -/
def subtreeKeys {n : ℕ} (P : BinaryTree (Fin n)) (address : List Bool) : Set (Fin n) :=
  {key | ∃ suffix, P.get (addressIndex (address ++ suffix)) = some key}

/-- A node together with its left subtree. -/
def leftRegion {n : ℕ} (P : BinaryTree (Fin n)) (address : List Bool) : Set (Fin n) :=
  {key | P.get (addressIndex address) = some key} ∪ subtreeKeys P (address ++ [false])

/-- The right subtree, excluding the node itself. -/
def rightRegion {n : ℕ} (P : BinaryTree (Fin n)) (address : List Bool) : Set (Fin n) :=
  subtreeKeys P (address ++ [true])

/-- A complete BST on all keys: occupied breadth-first positions are exactly `1, …, n`,
each key occurs once, and left/right descendants are strictly smaller/larger than their root.
`Fin n` represents the source's `[n]` by `key ↦ key.val + 1`. Demaine, Harmon, Iacono and
Pătraşcu (FOCS 2004, Sec. 2) take the reference tree perfect, with `n` one less than a power of
two. -/
def IsReferenceTree {n : ℕ} (P : BinaryTree (Fin n)) : Prop :=
  (∀ address, (P.get (addressIndex address)).isSome ↔ heapIndex address ≤ n) ∧
  (∀ key, ∃! address, P.get (addressIndex address) = some key) ∧
  (∀ address key, P.get (addressIndex address) = some key →
    (∀ x ∈ subtreeKeys P (address ++ [false]), x < key) ∧
    (∀ x ∈ rightRegion P address, key < x))

/-- The most recent access lying in the subtree of the node at an address, if any; accesses are
listed oldest first. -/
noncomputable def mostRecent {n : ℕ} (P : BinaryTree (Fin n))
    (history : List (Fin n)) (address : List Bool) : Option (Fin n) := by
  classical
  exact history.reverse.find? (fun key => decide (key ∈ subtreeKeys P address))

/-- A leaf has no preferred child. At an internal node, the last access in its subtree
selects the left or right child according to its region; no such access selects no child. -/
noncomputable def preferredChild {n : ℕ} (P : BinaryTree (Fin n))
    (history : List (Fin n)) (address : List Bool) : Option (List Bool) := by
  classical
  exact
    if (P.get (addressIndex (address ++ [false]))).isSome ∨
        (P.get (addressIndex (address ++ [true]))).isSome then
      match mostRecent P history address with
      | none => none
      | some key =>
        if key ∈ leftRegion P address then
          if (P.get (addressIndex (address ++ [false]))).isSome then
            some (address ++ [false]) else none
        else
          if (P.get (addressIndex (address ++ [true]))).isSome then
            some (address ++ [true]) else none
    else none

/-- A nonempty maximal path of occupied nodes following preferred children. Its first node
is not a preferred child, and its last node has no preferred child. -/
def IsPreferredPath {n : ℕ} (P : BinaryTree (Fin n)) (history : List (Fin n))
    (path : List (List Bool)) : Prop :=
  path ≠ [] ∧
  (∀ address ∈ path, (P.get (addressIndex address)).isSome) ∧
  path.IsChain (fun address next => preferredChild P history address = some next) ∧
  (∀ address, path.head? = some address →
    ∀ parent, preferredChild P history parent ≠ some address) ∧
  (∀ address, path.getLast? = some address → preferredChild P history address = none)

/-- **Preferred children and preferred paths.** Fix a complete reference BST `P` on `[n]`.
Here complete means levels are filled from left to right, as expressed by `IsReferenceTree`;
if `n + 1 = 2^height`, all occupied nodes have depth less than `height`, so the tree is perfect.
At time `time`, the history is the first `time` accesses, oldest first. The most recent access
within each internal node's subtree selects its left child for the node itself or a key in its
left subtree, and its right child for a key in its right subtree. Never-accessed subtrees and
leaves have no preferred child. Maximal preferred paths start at nodes that are not preferred
children and end at nodes without preferred children. They partition all keys, contain no
repeated nodes, and have at most `Nat.clog 2 (n + 1)` nodes, the ceiling of `log₂(n + 1)`.

Source: Erik D. Demaine, Dion Harmon, John Iacono and Mihai Pătraşcu,
*Dynamic Optimality—Almost*, SIAM Journal on Computing 37(1) (2007); FOCS (2004). -/
theorem_wanted preferredPaths_partition_and_length {n : ℕ} (P : BinaryTree (Fin n))
    (hP : IsReferenceTree P) (accesses : List (Fin n)) (time : ℕ) :
    (∀ key : Fin n, ∃! path : List (List Bool),
      IsPreferredPath P (accesses.take time) path ∧
        ∃ address ∈ path, P.get (addressIndex address) = some key) ∧
    (∀ path, IsPreferredPath P (accesses.take time) path →
      path.Nodup ∧ path.length ≤ Nat.clog 2 (n + 1)) ∧
    (∀ height : ℕ, n + 1 = 2 ^ height →
      ∀ address, (P.get (addressIndex address)).isSome ↔ address.length < height)

end Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths
