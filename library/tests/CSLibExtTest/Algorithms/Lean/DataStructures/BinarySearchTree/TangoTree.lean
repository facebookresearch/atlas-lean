/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.TangoTree

/-! # Tango trees on three keys

The reference tree is the perfect tree on the keys `0 < 1 < 2`.

* Before any access no node has a preferred child, so each node is a preferred path on its own;
  the tree with three single-node auxiliary trees is a tango tree, and a red root is rejected.
* After the access to `0` the root prefers its left child, so the preferred paths are
  `{1, 0}` and `{2}`; the tree whose root auxiliary tree is a black `1` with a red left child
  `0` (depths `0` and `1`, so least depth `0` and greatest depth `1` at the root), with `2`
  hanging below `1`, is a tango tree, and a wrong greatest depth at the root is rejected.
-/

namespace CSLibExtTest.Algorithms.Lean.DataStructures.BinarySearchTree.TangoTree

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths
open Cslib.Algorithms.Lean.BinarySearchTree.TangoTree

-- The perfect reference tree on the keys `0 < 1 < 2`.
private def ref : BinaryTree (Fin 3) := .node 1 (.node 0 .nil .nil) (.node 2 .nil .nil)

-- A node of the given color holding `key` with depths `d`, `lo`, `hi`, and the given mark.
private def mkNode (color : RedBlackTree.Color) (key : Fin 3) (d lo hi : ℕ) (mark : Bool) :
    Node 3 :=
  ⟨color, ⟨key, d, lo, hi⟩, mark⟩

private def leftLeaf : BinaryTree (Node 3) := .node (mkNode .black 0 1 1 1 true) .nil .nil
private def rightLeaf : BinaryTree (Node 3) := .node (mkNode .black 2 1 1 1 true) .nil .nil

-- Before any access: three single-node auxiliary trees.
private def tango (color : RedBlackTree.Color) : BinaryTree (Node 3) :=
  .node (mkNode color 1 0 0 0 true) leftLeaf rightLeaf

-- After the access to `0`: the root auxiliary tree holds `1` and `0`; `hi` is the root's
-- greatest depth (`1` is correct).
private def tangoAfter (hi : ℕ) : BinaryTree (Node 3) :=
  .node (mkNode .black 1 0 0 hi true) (.node (mkNode .red 0 1 1 1 false) .nil .nil) rightLeaf

private def keyTree : BinarySearchTree.AccessModel.Tree 3 where
  tree := .node 1 (.node 0 .nil .nil) (.node 2 .nil .nil)
  positive := by decide
  ordered := by simp only [BinarySearchTree.Ordered, BinarySearchTree.All]; decide
  full key := by
    have : key = 0 ∨ key = 1 ∨ key = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp

/-! ### Preferred children in the reference tree -/

private theorem get_ref_cons_cons (x y : Bool) (rest : List Bool) :
    ref.get (addressIndex (x :: y :: rest)) = none := by
  cases x <;> cases y <;> simp [ref, addressIndex, BinaryTree.get]

-- A node below the root is a leaf or empty, so it has no preferred child.
private theorem preferredChild_ref_cons (history : List (Fin 3)) (x : Bool) (rest : List Bool) :
    preferredChild ref history (x :: rest) = none := by
  have h : ∀ d : Bool, ref.get (addressIndex (x :: (rest ++ [d]))) = none := by
    intro d
    cases rest with
    | nil => exact get_ref_cons_cons x d []
    | cons y rest => exact get_ref_cons_cons x y (rest ++ [d])
  simp [preferredChild, h]

private theorem preferredChild_ref_nil_nil : preferredChild ref [] [] = none := by
  simp [preferredChild, mostRecent]

private theorem preferredChild_ref_access_zero : preferredChild ref [0] [] = some [false] := by
  have hsub : (0 : Fin 3) ∈ subtreeKeys ref [] := ⟨[false], rfl⟩
  have hleft : (0 : Fin 3) ∈ leftRegion ref [] := Or.inr ⟨[], rfl⟩
  have hl : ref.get (addressIndex ([] ++ [false])) = some 0 := rfl
  unfold preferredChild mostRecent
  simp only [List.reverse_singleton, List.find?_cons, List.find?_nil, hl,
    Option.isSome_some, true_or, ↓reduceIte]
  split
  · next h =>
    split at h
    · simp at h
    · next hd => exact absurd hsub (by simpa using hd)
  · next key h =>
    split at h
    · next hd =>
      simp only [Option.some.injEq] at h
      subst h
      simp [hleft]
    · next hd => exact absurd hsub (by simpa using hd)

private theorem preferredChild_ne_nil (history : List (Fin 3)) (parent : List Bool) :
    preferredChild ref history parent ≠ some [] := by
  unfold preferredChild
  split_ifs <;> (try split) <;> (try split_ifs) <;> simp

-- A path that stops at its first node is preferred when its node is occupied, is the preferred
-- child of no node, and has no preferred child.
private theorem isPreferredPath_singleton (history : List (Fin 3)) (address : List Bool)
    (hocc : (ref.get (addressIndex address)).isSome)
    (hhead : ∀ parent, preferredChild ref history parent ≠ some address)
    (hlast : preferredChild ref history address = none) :
    IsPreferredPath ref history [address] := by
  refine ⟨List.cons_ne_nil _ _, by simpa using hocc, List.IsChain.singleton _, ?_, ?_⟩
  · intro a ha
    simp only [List.head?_cons, Option.some.injEq] at ha
    exact ha ▸ hhead
  · intro a ha
    simp only [List.getLast?_singleton, Option.some.injEq] at ha
    exact ha ▸ hlast

-- A preferred path starting at a node with no preferred child consists of that node alone.
private theorem eq_singleton_of_isPreferredPath {history : List (Fin 3)} {address : List Bool}
    {path : List (List Bool)} (h : IsPreferredPath ref history path)
    (hhead : path.head? = some address)
    (hnone : preferredChild ref history address = none) : path = [address] := by
  obtain ⟨-, -, hchain, -, -⟩ := h
  match path, hhead, hchain with
  | [a], hhead, _ => simpa using hhead
  | a :: b :: rest, hhead, hchain =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have := (List.isChain_cons_cons.1 hchain).1
    simp [hnone] at this

/-! ### Auxiliary trees -/

private theorem valid_single (key : Fin 3) (d : ℕ) :
    RedBlackTree.Valid (.node .black .empty (⟨key, d, d, d⟩ : Entry 3) .empty) := by
  simp [RedBlackTree.Valid, RedBlackTree.Ordered, RedBlackTree.erase,
    BinarySearchTree.Ordered, BinarySearchTree.All, RedBlackTree.RedOk,
    RedBlackTree.Balanced, RedBlackTree.colorOf]

-- A single black node with a correct entry is an auxiliary tree of a one-node path.
private theorem isAuxiliaryTree_single (address : List Bool) (key : Fin 3)
    (hkey : ref.get (addressIndex address) = some key) :
    IsAuxiliaryTree ref [address]
      (.node .black .empty ⟨key, address.length, address.length, address.length⟩ .empty) := by
  rw [isAuxiliaryTree_iff]
  refine ⟨valid_single _ _, ?_, ?_⟩
  · intro k
    simp [hkey, eq_comm]
  · rw [isAugmented_node]
    refine ⟨⟨address, hkey, rfl⟩, ⟨⟨⟨key, address.length, address.length, address.length⟩,
      by simp, rfl⟩, ?_⟩, ⟨⟨⟨key, address.length, address.length, address.length⟩, by simp, rfl⟩,
      ?_⟩, isAugmented_empty _, isAugmented_empty _⟩
    · rintro d ⟨e, he, rfl⟩
      simp at he
      simp [he]
    · rintro d ⟨e, he, rfl⟩
      simp at he
      simp [he]

-- A leaf of the reference tree that is a preferred path on its own is represented by a single
-- marked black node.
private theorem represents_leaf (history : List (Fin 3)) (direction : Bool) (key : Fin 3)
    (hkey : ref.get (addressIndex [direction]) = some key)
    (hhead : ∀ parent, preferredChild ref history parent ≠ some [direction]) :
    Represents ref history [[direction]] (.node (mkNode .black key 1 1 1 true) .nil .nil) := by
  refine .intro (fun _ => [])
    (isPreferredPath_singleton _ _ (by simp [hkey]) hhead (preferredChild_ref_cons _ _ _))
    ?_ ?_ ?_ ?_
  · simpa [auxTreeAt_node, auxTreeAt_nil, mkNode] using
      isAuxiliaryTree_single [direction] key hkey
  · simp [hangingAt_node, hangingAt_nil, mkNode]
  · simp [hangingAt_node, hangingAt_nil, mkNode]
  · intro child hchild hchildPath
    obtain ⟨a, ha, d, hd⟩ := (isChildPath_iff _ _).1 hchildPath
    simp only [List.mem_singleton] at ha
    subst ha
    have hocc := hchild.2.1 _ (List.mem_of_mem_head? hd)
    simp [get_ref_cons_cons] at hocc

/-! ### Before any access -/

private theorem auxTreeAt_tango (color : RedBlackTree.Color) :
    auxTreeAt true (tango color) = .node color .empty ⟨1, 0, 0, 0⟩ .empty := by
  simp [tango, auxTreeAt_node, leftLeaf, rightLeaf, mkNode]

private theorem hangingAt_tango (color : RedBlackTree.Color) :
    hangingAt true (tango color) = [leftLeaf, rightLeaf] := by
  simp [tango, hangingAt_node, leftLeaf, rightLeaf, mkNode]

private theorem not_preferredChild_nil (address : List Bool) (parent : List Bool) :
    preferredChild ref [] parent ≠ some address := by
  cases parent with
  | nil => simp [preferredChild_ref_nil_nil]
  | cons x rest => simp [preferredChild_ref_cons]

-- Before any access, the tree with a black root is a tango tree for the reference tree.
example : IsTangoTree ref [] (tango .black) := by
  rw [isTangoTree_iff]
  refine ⟨⟨keyTree, rfl⟩, ⟨_, _, _, rfl, rfl⟩, [[]], List.mem_singleton_self _, ?_⟩
  refine .intro (fun S => match S with
      | .nil => []
      | .node v _ _ => [[decide (v.entry.key = 2)]])
    (isPreferredPath_singleton _ _ (by simp [ref, addressIndex, BinaryTree.get])
      (not_preferredChild_nil _) preferredChild_ref_nil_nil) ?_ ?_ ?_ ?_
  · rw [auxTreeAt_tango]
    exact isAuxiliaryTree_single [] 1 rfl
  · rw [hangingAt_tango]
    simp [isChildPath_iff, leftLeaf, rightLeaf, mkNode]
  · rw [hangingAt_tango]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨represents_leaf [] false 0 rfl (not_preferredChild_nil _),
      represents_leaf [] true 2 rfl (not_preferredChild_nil _)⟩
  · intro child hchild hchildPath
    obtain ⟨a, ha, d, hd⟩ := (isChildPath_iff _ _).1 hchildPath
    simp only [List.mem_singleton] at ha
    subst ha
    rw [eq_singleton_of_isPreferredPath hchild hd (preferredChild_ref_cons _ _ _), hangingAt_tango]
    cases d <;> simp [leftLeaf, rightLeaf, mkNode]

-- With a red root the auxiliary tree at the top is not a valid red-black tree.
example : ¬ IsTangoTree ref [] (tango .red) := by
  rw [isTangoTree_iff]
  rintro ⟨-, -, path, -, hrep⟩
  cases hrep with
  | intro childOf _ haux _ _ _ =>
    have hcolor := ((isAuxiliaryTree_iff _ _ _).1 haux).1.2.2.2
    rw [auxTreeAt_tango] at hcolor
    simp [RedBlackTree.colorOf] at hcolor

/-! ### After the access to `0` -/

private def rootEntry (hi : ℕ) : Entry 3 := ⟨1, 0, 0, hi⟩
private def zeroEntry : Entry 3 := ⟨0, 1, 1, 1⟩

private theorem auxTreeAt_tangoAfter (hi : ℕ) :
    auxTreeAt true (tangoAfter hi) =
      .node .black (.node .red .empty zeroEntry .empty) (rootEntry hi) .empty := by
  simp [tangoAfter, auxTreeAt_node, auxTreeAt_nil, rightLeaf, mkNode, rootEntry, zeroEntry]

private theorem hangingAt_tangoAfter (hi : ℕ) : hangingAt true (tangoAfter hi) = [rightLeaf] := by
  simp [tangoAfter, hangingAt_node, hangingAt_nil, rightLeaf, mkNode]

private theorem not_preferredChild_right (parent : List Bool) :
    preferredChild ref [0] parent ≠ some [true] := by
  cases parent with
  | nil => simp [preferredChild_ref_access_zero]
  | cons x rest => simp [preferredChild_ref_cons]

private theorem not_preferredChild_root (parent : List Bool) :
    preferredChild ref [0] parent ≠ some [] := preferredChild_ne_nil _ _

private theorem isPreferredPath_root_after : IsPreferredPath ref [0] [[], [false]] := by
  refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [ref, addressIndex, BinaryTree.get]
  · exact List.isChain_cons_cons.2 ⟨preferredChild_ref_access_zero, List.IsChain.singleton _⟩
  · intro a ha
    simp only [List.head?_cons, Option.some.injEq] at ha
    exact ha ▸ not_preferredChild_root
  · intro a ha
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at ha
    exact ha ▸ preferredChild_ref_cons _ _ _

private theorem keys_root_after (key : Fin 3) :
    (∃ e ∈ (.node .black (.node .red .empty zeroEntry .empty) (rootEntry 1) .empty :
        RedBlackTree.Tree (Entry 3)), e.key = key) ↔
      ∃ address ∈ [[], [false]], ref.get (addressIndex address) = some key := by
  simp [zeroEntry, rootEntry, ref, addressIndex, BinaryTree.get, eq_comm, or_comm]

private theorem isAuxiliaryTree_root_after :
    IsAuxiliaryTree ref [[], [false]]
      (.node .black (.node .red .empty zeroEntry .empty) (rootEntry 1) .empty) := by
  rw [isAuxiliaryTree_iff]
  refine ⟨?_, keys_root_after, ?_⟩
  · simp [RedBlackTree.Valid, RedBlackTree.Ordered, RedBlackTree.erase,
      BinarySearchTree.Ordered, BinarySearchTree.All, RedBlackTree.RedOk,
      RedBlackTree.Balanced, RedBlackTree.colorOf, RedBlackTree.blackHeight, entry_lt_iff,
      zeroEntry, rootEntry]
  · rw [isAugmented_node, isAugmented_node]
    refine ⟨⟨[], rfl, rfl⟩, ⟨⟨rootEntry 1, by simp, rfl⟩, ?_⟩,
      ⟨⟨zeroEntry, by simp, rfl⟩, ?_⟩,
      ⟨⟨[false], rfl, rfl⟩, ⟨⟨zeroEntry, by simp, rfl⟩, ?_⟩, ⟨⟨zeroEntry, by simp, rfl⟩, ?_⟩,
        isAugmented_empty _, isAugmented_empty _⟩, isAugmented_empty _⟩
    · rintro d ⟨e, -, rfl⟩
      exact Nat.zero_le _
    · rintro d ⟨e, he, rfl⟩
      simp only [RedBlackTree.mem_node, RedBlackTree.mem_empty, false_or, or_false] at he
      rcases he with rfl | rfl <;> simp [zeroEntry, rootEntry]
    · rintro d ⟨e, he, rfl⟩
      simp only [RedBlackTree.mem_node, RedBlackTree.mem_empty, false_or, or_false] at he
      simp [he, zeroEntry]
    · rintro d ⟨e, he, rfl⟩
      simp only [RedBlackTree.mem_node, RedBlackTree.mem_empty, false_or, or_false] at he
      simp [he, zeroEntry]

-- After the access to `0`, the tree with root auxiliary tree `{1, 0}` and `2` hanging below `1`
-- is a tango tree for the reference tree.
example : IsTangoTree ref [0] (tangoAfter 1) := by
  rw [isTangoTree_iff]
  refine ⟨⟨keyTree, rfl⟩, ⟨_, _, _, rfl, rfl⟩, [[], [false]], by simp, ?_⟩
  refine .intro (fun _ => [[true]]) isPreferredPath_root_after ?_ ?_ ?_ ?_
  · rw [auxTreeAt_tangoAfter]
    exact isAuxiliaryTree_root_after
  · rw [hangingAt_tangoAfter]
    simp [isChildPath_iff]
  · rw [hangingAt_tangoAfter]
    simpa [rightLeaf] using represents_leaf [0] true 2 rfl not_preferredChild_right
  · intro child hchild hchildPath
    obtain ⟨a, ha, d, hd⟩ := (isChildPath_iff _ _).1 hchildPath
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · cases d
      · -- the left child is the root's preferred child, so no preferred path starts there
        have := hchild.2.2.2.1 _ hd []
        exact absurd preferredChild_ref_access_zero this
      · rw [eq_singleton_of_isPreferredPath hchild hd (preferredChild_ref_cons _ _ _),
          hangingAt_tangoAfter]
        simp
    · have hocc := hchild.2.1 _ (List.mem_of_mem_head? hd)
      simp [get_ref_cons_cons] at hocc

-- A greatest depth of `0` at the root is wrong: the left child stores depth `1`.
example : ¬ IsTangoTree ref [0] (tangoAfter 0) := by
  rw [isTangoTree_iff]
  rintro ⟨-, -, path, -, hrep⟩
  cases hrep with
  | intro childOf _ haux _ _ _ =>
    have haug := ((isAuxiliaryTree_iff _ _ _).1 haux).2.2
    rw [auxTreeAt_tangoAfter, isAugmented_node] at haug
    have := haug.2.2.1.2 ⟨zeroEntry, by simp, rfl⟩
    simp [zeroEntry, rootEntry] at this

end CSLibExtTest.Algorithms.Lean.DataStructures.BinarySearchTree.TangoTree
