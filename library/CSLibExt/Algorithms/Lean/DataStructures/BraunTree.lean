/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Splice
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Array
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.FlexibleArray
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.OfList
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.ToList
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Size
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Balance
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Complete
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.PriorityQueue
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.ReplaceMin
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Sorting

/-!
# Braun trees, arrays, and priority queues via Braun trees

Braun trees, the array and flexible-array ADTs built on them,
linear-time conversions between lists and Braun trees, priority queues
built on Braun trees, and sorting via those queues, with their
running-time bounds. Import the submodules separately when only one
API is needed.

Module map:

* `BraunTree.Basic` — the `BinaryTree` carrier, `numNodes` / `height` /
  `minHeight`, `braun` / `acomplete` / `complete`, and the height /
  size / logarithm bounds.
* `BraunTree.Splice` — list interleaving (`List.interleave`) and its cost.
* `BraunTree.Array` — the array implementation on Braun trees
  (`list`, `lookup1`, `update1`, `adds`, `ofList`), the `BraunArray` ADT,
  tries, the Braun-indices characterisation, and the §11.3.2
  running-time bounds.
* `BraunTree.FlexibleArray` — `del_hi` / `add_lo` / `flexMerge` /
  `del_lo`, the flexible-array operations, `del_lo2`, and the §11.4
  running-time bounds.
* `BraunTree.OfList` — `take_nths`, `braun_list`, `nodes`, `brauns`
  (level-by-level construction and its correctness), and its
  running-time bound.
* `BraunTree.ToList` — `list_fast_rec` / `list_fast`
  (breadth-first traversal) and `Tlist_fast_rec` (its running-time
  bound).
* `BraunTree.Size` — `diff` / `size_fast` (fast size), `braun_of`,
  `braun_of_naive` (naive construction), and the running time of
  `size_fast`.
* `BraunTree.Balance` — `bal` (balanced-tree construction, with the
  almost-completeness result) and its linear running time.
* `BraunTree.Complete` — the `Nat.clog 2` closed form of the height
  of an almost-complete tree, from `Basic`.
* `BraunTree.PriorityQueue` — min-priority queues on Braun trees
  (`insert`, `delLeft`, `siftDown`, `delMin`, `isEmpty`; root access
  reuses `SplayTree.root?`),
  their correctness, and the priority-queue ADT discharge.
* `BraunTree.ReplaceMin` — a second deletion (`delMin2`, via `heapMerge`)
  and the second ADT discharge.
* `BraunTree.Sorting` — sorting via the priority queues (insertion /
  `mergeHeaps` extraction, and bottom-up `heapify` / `delMin` extraction),
  with the `O(n log n)` step-count bounds.

The Ω(n lg n) lower bound for `array` (§7.3's Θ(n lg n) claim) is
not formalised; only the O(n lg n) upper bound (`Tadds_le_array`)
is proved. The `T*` counters are explicit step-cost models, not total
runtime; see each module for its cost model.

## Reference

Tobias Nipkow (ed.), *Functional Data Structures and Algorithms*
(ACM Books, 2025; text version of July 27, 2026). The same
development is formalised in Isabelle in the Isabelle
distribution's `HOL-Data_Structures` theories (`Braun_Tree.thy`,
`Array_Braun.thy`, `Array_Specs.thy`, `Balance.thy`). The
priority-queue and sorting developments are the Archive of Formal
Proofs entry `Priority_Queue_Braun` (`Priority_Queue_Braun.thy`,
`Priority_Queue_Braun2.thy`, `Sorting_Braun.thy`).

## Provenance

The priority-queue and sorting modules were written directly from the
Archive of Formal Proofs theories above; each carries an attribution
block for the theory it adapts. The array modules (`Basic`, `Splice`,
`BraunArray`, `FlexibleArray`, `OfList`, `ToList`, `Size`, `Balance`) follow
the author's earlier Chapter 11 Lean conversion (unpublished, namespace
`FDSA11`), which formalises the same development from the book and the
Isabelle theories; the portions adapted from the Isabelle theories are
credited in each module's attribution block.
-/
