/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.PairingHeap

/-!
# Concrete pairing-heap tests

Natural-number examples for the three representations: `List2` singleton
merges, `pass1`, `mergePairs`, duplicate insertion, and deletion from a root
with three children; `Tree` and `List1` singleton merges and their multiset,
invariant, stored-root, and deletion results; and a `List1`
`pass2 (pass1 hs) = mergePairs hs` example. The one cost example is a
concrete `List2` assigned-cost identity, not an amortized or total-runtime
claim.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.PairingHeapTests

open PairingHeap

/-- The singleton `List2` heap `some (List2.Hp.mk a [])`, for `a : ℕ`. -/
def singleton2 (a : ℕ) : List2.Heap ℕ := some (List2.Hp.mk a [])

example : List2.merge (singleton2 0) (singleton2 1) =
    some (List2.Hp.mk 0 [List2.Hp.mk 1 []]) := by
  simp [singleton2, List2.merge, List2.link]

example : List2.merge (singleton2 1) (singleton2 0) =
    some (List2.Hp.mk 0 [List2.Hp.mk 1 []]) := by
  simp [singleton2, List2.merge, List2.link]

example : List2.msetHeap (List2.merge (singleton2 0) (singleton2 1)) =
    {0} + {1} := by
  rw [List2.mset_merge]
  simp [singleton2, List2.msetHp_eq, List2.msetHpList_nil]

example : List2.invar (List2.merge (singleton2 0) (singleton2 1)) := by
  apply List2.invar_merge
  · simp [singleton2, List2.php_eq, List2.phpList_nil]
  · simp [singleton2, List2.php_eq, List2.phpList_nil]

example : List2.getMin (List2.merge (singleton2 0) (singleton2 1)) = some 0 := by
  simp [singleton2, List2.merge, List2.link, List2.getMin]

example : List2.delMin (List2.merge (singleton2 0) (singleton2 1)) =
    singleton2 1 := by
  simp [singleton2, List2.merge, List2.link, List2.delMin, List2.pass1, List2.pass2]

example : List2.pass1 [List2.Hp.mk 0 [], List2.Hp.mk 1 [], List2.Hp.mk 2 []] =
    [List2.Hp.mk 0 [List2.Hp.mk 1 []], List2.Hp.mk 2 []] := by
  simp [List2.pass1, List2.link]

/-- For the three singleton nodes with roots `0`, `1`, and `2` in that order,
`List2.mergePairs` equals `List2.pass2` after `List2.pass1`. -/
example : List2.mergePairs [List2.Hp.mk 0 [], List2.Hp.mk 1 [], List2.Hp.mk 2 []] =
    List2.pass2 (List2.pass1 [List2.Hp.mk 0 [], List2.Hp.mk 1 [], List2.Hp.mk 2 []]) :=
  List2.mergePairs_eq _

/-- With `hs` the list of the two singleton nodes with roots `0` and `1`,
the assigned costs satisfy
`List2.Tpass2 (List2.pass1 hs) + List2.Tpass1 hs = 4`. -/
example : List2.Tpass2 (List2.pass1 [List2.Hp.mk 0 [], List2.Hp.mk 1 []]) +
    List2.Tpass1 [List2.Hp.mk 0 [], List2.Hp.mk 1 []] = 4 :=
  List2.Tpass2_pass1_add_Tpass1 _

/-- Inserting `3` twice into `List2.empty` gives a heap whose
`List2.msetHeap` is `{3} + {3}`. -/
example : List2.msetHeap (List2.insert 3
      (List2.insert 3 (List2.empty : List2.Heap ℕ))) = {3} + {3} := by
  simp [List2.mset_insert, List2.empty]

/-- After inserting `3` twice into `List2.empty`, `List2.getMin` returns
`some 3`. -/
example : List2.getMin (List2.insert 3
      (List2.insert 3 (List2.empty : List2.Heap ℕ))) = some 3 := by
  simp [List2.empty, List2.insert, List2.link, List2.getMin]

/-- After inserting `3` twice into `List2.empty` and applying
`List2.delMin`, the resulting `List2.msetHeap` is `{3}`. -/
example : List2.msetHeap (List2.delMin (List2.insert 3
      (List2.insert 3 (List2.empty : List2.Heap ℕ)))) = {3} := by
  have hmin : List2.getMin (List2.insert 3
      (List2.insert 3 (List2.empty : List2.Heap ℕ))) = some 3 := by
    simp [List2.empty, List2.insert, List2.link, List2.getMin]
  rw [List2.mset_delMin _ _ hmin]
  simp [List2.mset_insert, List2.empty]

/-- The `List2` heap with stored root `1` and singleton child nodes with
roots `5`, `2`, and `4`, in that order. -/
def threeChild : List2.Heap ℕ :=
  some (List2.Hp.mk 1 [List2.Hp.mk 5 [], List2.Hp.mk 2 [],
    List2.Hp.mk 4 []])

/-- `List2.getMin (List2.delMin threeChild) = some 2`. -/
example : List2.getMin (List2.delMin threeChild) = some 2 := by
  simp [threeChild, List2.delMin, List2.pass1, List2.pass2, List2.link,
    List2.getMin]

/-- `List2.msetHeap (List2.delMin threeChild) = {2, 4, 5}`. -/
example : List2.msetHeap (List2.delMin threeChild) = {2, 4, 5} := by
  simp [threeChild, List2.delMin, List2.pass1, List2.pass2, List2.link,
    List2.msetHeap, List2.msetHp_eq, List2.msetHpList_cons,
    List2.msetHpList_nil]

/-- `List2.invar (List2.delMin threeChild)`. -/
example : List2.invar (List2.delMin threeChild) := by
  apply List2.invar_delMin
  simp only [threeChild, List2.invar_some, List2.php_eq]
  refine ⟨?_, ?_⟩
  · intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl
    · intro y hy
      rw [List2.msetHp_eq, List2.msetHpList_nil, Multiset.mem_cons] at hy
      rcases hy with rfl | hy
      · norm_num
      · exact absurd hy (Multiset.notMem_zero y)
    · intro y hy
      rw [List2.msetHp_eq, List2.msetHpList_nil, Multiset.mem_cons] at hy
      rcases hy with rfl | hy
      · norm_num
      · exact absurd hy (Multiset.notMem_zero y)
    · intro y hy
      rw [List2.msetHp_eq, List2.msetHpList_nil, Multiset.mem_cons] at hy
      rcases hy with rfl | hy
      · norm_num
      · exact absurd hy (Multiset.notMem_zero y)
  · simp [List2.phpList_cons, List2.php_eq, List2.phpList_nil]

/-- The singleton `Tree` heap `BinaryTree.node a BinaryTree.nil`
`BinaryTree.nil`, for `a : ℕ`. -/
def singletonT (a : ℕ) : BinaryTree ℕ :=
  BinaryTree.node a BinaryTree.nil BinaryTree.nil

example : Tree.merge (singletonT 0) (singletonT 1) =
    BinaryTree.node 0 (singletonT 1) BinaryTree.nil := by
  simp [singletonT, Tree.merge, Tree.link]

example : Tree.merge (singletonT 1) (singletonT 0) =
    BinaryTree.node 0 (singletonT 1) BinaryTree.nil := by
  simp [singletonT, Tree.merge, Tree.link]

example : Tree.msetTree (Tree.merge (singletonT 0) (singletonT 1)) =
    {0} + {1} := by
  have h1 : Tree.isRoot (singletonT 0) := by simp [singletonT, Tree.isRoot_node]
  have h2 : Tree.isRoot (singletonT 1) := by simp [singletonT, Tree.isRoot_node]
  rw [Tree.mset_merge h1 h2]
  simp [singletonT, Tree.msetTree]

example : Tree.isRoot (Tree.merge (singletonT 0) (singletonT 1)) := by
  have h1 : Tree.isRoot (singletonT 0) := by simp [singletonT, Tree.isRoot_node]
  have h2 : Tree.isRoot (singletonT 1) := by simp [singletonT, Tree.isRoot_node]
  exact Tree.isRoot_merge h1 h2

example : Tree.getMin (Tree.merge (singletonT 0) (singletonT 1)) = some 0 := by
  simp [singletonT, Tree.merge, Tree.link, Tree.getMin]

example : Tree.delMin (Tree.merge (singletonT 0) (singletonT 1)) =
    singletonT 1 := by
  simp [singletonT, Tree.merge, Tree.link, Tree.delMin, Tree.pass1, Tree.pass2]

example : Tree.pheap (Tree.merge (singletonT 0) (singletonT 1)) := by
  have h1 : Tree.isRoot (singletonT 0) := by simp [singletonT, Tree.isRoot_node]
  have h2 : Tree.isRoot (singletonT 1) := by simp [singletonT, Tree.isRoot_node]
  have p1 : Tree.pheap (singletonT 0) := Tree.pheap_singleton 0
  have p2 : Tree.pheap (singletonT 1) := Tree.pheap_singleton 1
  exact Tree.pheap_merge h1 h2 p1 p2

/-- The singleton `List1` heap `List1.Heap.hp a []`, for `a : ℕ`. -/
def singleton1 (a : ℕ) : List1.Heap ℕ := List1.Heap.hp a []

example : List1.merge (singleton1 0) (singleton1 1) =
    List1.Heap.hp 0 [List1.Heap.hp 1 []] := by
  simp [singleton1, List1.merge]

example : List1.merge (singleton1 1) (singleton1 0) =
    List1.Heap.hp 0 [List1.Heap.hp 1 []] := by
  simp [singleton1, List1.merge]

example : List1.msetHeap (List1.merge (singleton1 0) (singleton1 1)) =
    {0} + {1} := by
  rw [List1.mset_merge]
  simp [singleton1, List1.msetHeap]

example : List1.pheap (List1.merge (singleton1 0) (singleton1 1)) := by
  apply List1.pheap_merge
  · simp [singleton1, List1.pheap]
  · simp [singleton1, List1.pheap]

example : List1.getMin (List1.merge (singleton1 0) (singleton1 1)) = some 0 := by
  simp [singleton1, List1.merge, List1.getMin]

example : List1.delMin (List1.merge (singleton1 0) (singleton1 1)) =
    singleton1 1 := by
  simp [singleton1, List1.merge, List1.delMin, List1.pass1, List1.pass2]

/-- For the three singleton `List1` heaps with roots `0`, `1`, and `2` in
that order, `List1.pass2` after `List1.pass1` equals `List1.mergePairs`. -/
example : List1.pass2 (List1.pass1 [List1.Heap.hp 0 [], List1.Heap.hp 1 [],
      List1.Heap.hp 2 []]) =
    List1.mergePairs [List1.Heap.hp 0 [], List1.Heap.hp 1 [],
      List1.Heap.hp 2 []] :=
  List1.pass12_mergePairs _

end PairingHeapTests

end Cslib.Algorithms.Lean
