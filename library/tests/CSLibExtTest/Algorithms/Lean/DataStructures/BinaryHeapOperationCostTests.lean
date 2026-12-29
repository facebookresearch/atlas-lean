/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinaryHeap.OperationCost
public meta import CSLibExt.Algorithms.Lean.DataStructures.BinaryHeap.OperationCost

/-!
# Tests for binary-heap operation event costs

The generic clients check canonical results and logarithmic bounds. Concrete guards distinguish
the singleton case, where canonical extraction performs no swap, from extraction with at least
two entries, where root replacement contributes one swap before sift-down.
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BinaryHeapOperationCostTests

example {m n : Nat} (h : m ≤ n) : Nat.log2 m ≤ Nat.log2 n :=
  log2_mono h

example {α : Type} [LinearOrder α] (heap : MinHeap α) (value : α) :
    (heap.push value).data.size = heap.data.size + 1 :=
  heap.push_data_size value

example {α : Type} [LinearOrder α] {heap : MinHeap α} {value : α} {rest : MinHeap α}
    (h : heap.extractMin = some (value, rest)) :
    rest.data.size + 1 = heap.data.size :=
  heap.extractMin_data_size h

example {α : Type} [LinearOrder α] (heap : MinHeap α) (value : α) :
    (TimeM.heapPush heap value).ret = heap.push value :=
  TimeM.ret_heapPush heap value

example {α : Type} [LinearOrder α] (heap : MinHeap α) (value : α) :
    (TimeM.heapPush heap value).time =
      (TimeM.siftUp (heap.data.push value) heap.data.size).time :=
  TimeM.time_heapPush heap value

example {α : Type} [LinearOrder α] (heap : MinHeap α) (value : α) :
    (TimeM.heapPush heap value).time.1 ≤ Nat.log2 (heap.data.size + 1) ∧
      (TimeM.heapPush heap value).time.2 ≤ Nat.log2 (heap.data.size + 1) ∧
      (TimeM.heapPush heap value).time.1 + (TimeM.heapPush heap value).time.2 ≤
        2 * Nat.log2 (heap.data.size + 1) :=
  ⟨TimeM.comparisons_heapPush_le heap value, TimeM.swaps_heapPush_le heap value,
    TimeM.events_heapPush_le heap value⟩

example {α : Type} [LinearOrder α] (heap : MinHeap α) :
    (TimeM.heapExtractMin heap).ret = heap.extractMin :=
  TimeM.ret_heapExtractMin heap

example {α : Type} [LinearOrder α] (heap : MinHeap α) (hne : 0 < heap.data.size) :
    (TimeM.heapExtractTail heap hne).ret = heap.extractTail hne :=
  TimeM.ret_heapExtractTail heap hne

example {α : Type} [LinearOrder α] (heap : MinHeap α) (hne : 0 < heap.data.size)
    (htwo : 1 < heap.data.size) :
    (TimeM.heapExtractTail heap hne).time =
      (0, 1) + (TimeM.siftDown (moveLastToRoot heap.data hne) 0).time :=
  TimeM.time_heapExtractTail_of_one_lt heap hne htwo

example {α : Type} [LinearOrder α] (heap : MinHeap α) :
    (TimeM.heapExtractMin heap).time.1 ≤ 2 * Nat.log2 (heap.data.size - 1) ∧
      (TimeM.heapExtractMin heap).time.2 ≤ Nat.log2 (heap.data.size - 1) + 1 ∧
      (TimeM.heapExtractMin heap).time.1 + (TimeM.heapExtractMin heap).time.2 ≤
        3 * Nat.log2 (heap.data.size - 1) + 1 ∧
      (TimeM.heapExtractMin heap).time.1 + (TimeM.heapExtractMin heap).time.2 ≤
        3 * Nat.log2 heap.data.size + 1 :=
  ⟨TimeM.comparisons_heapExtractMin_le heap, TimeM.swaps_heapExtractMin_le heap,
    TimeM.events_heapExtractMin_le heap, TimeM.events_heapExtractMin_le_log2_size heap⟩

private def singleton : MinHeap Nat := MinHeap.empty.push 4

private def pair : MinHeap Nat := MinHeap.empty.push 1 |>.push 4

private def duplicates : MinHeap Nat :=
  MinHeap.empty.push 3 |>.push 1 |>.push 1 |>.push 2

private def seven : MinHeap Nat :=
  [1, 4, 2, 7, 8, 9, 3].foldl MinHeap.push MinHeap.empty

private def extractedData (result : Option (Nat × MinHeap Nat)) :
    Option (Nat × Array Nat) :=
  result.map fun value => (value.1, value.2.data)

#guard (TimeM.heapPush (MinHeap.empty : MinHeap Nat) 4).time == (0, 0)

#guard (TimeM.heapPush seven 0).time == (3, 3)

#guard (TimeM.heapPush seven 0).ret.data == (seven.push 0).data

#guard (TimeM.heapPush seven 10).time == (1, 0)

#guard (TimeM.heapExtractMin (MinHeap.empty : MinHeap Nat)).time == (0, 0)

-- Canonical singleton extraction returns the empty heap directly, without a swap.
#guard (TimeM.heapExtractMin singleton).time == (0, 0)

#guard extractedData (TimeM.heapExtractMin singleton).ret == some (4, #[])

-- With two entries, the sole event is the root-replacement swap; sift-down has no child.
#guard (TimeM.heapExtractMin pair).time == (0, 1)

#guard extractedData (TimeM.heapExtractMin pair).ret == some (1, #[4])

-- Two comparisons choose and move the smaller child; the second swap is root replacement.
#guard (TimeM.heapExtractMin duplicates).time == (2, 2)

#guard extractedData (TimeM.heapExtractMin duplicates).ret ==
  extractedData duplicates.extractMin

#guard (TimeM.heapExtractMin seven).time == (3, 2)

#guard extractedData (TimeM.heapExtractMin seven).ret == some (1, #[2, 4, 3, 7, 8, 9])

end Cslib.Algorithms.Lean.BinaryHeapOperationCostTests
