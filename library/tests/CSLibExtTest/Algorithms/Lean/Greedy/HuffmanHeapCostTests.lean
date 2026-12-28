/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.HuffmanHeapCost
public meta import CSLibExt.Algorithms.Lean.Greedy.HuffmanHeapCost

/-!
# Tests for Huffman heap-event costs

These clients check that the instrumented initial pushes, loop, and full construction retain the
canonical results and expose the proved heap-event bounds. Concrete guards also record that a
failed table lookup keeps the extraction cost already incurred, while validation failure has no
heap cost because validation itself lies outside the model.
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.HuffmanHeapCostTests

example {heap : MinHeap HuffmanPriority} {choice : HuffmanTwoMin}
    (h : extractTwoMin? heap = some choice) :
    choice.rest.data.size + 2 = heap.data.size :=
  extractTwoMin_rest_data_size h

example {α : Type 1} (input : List (α × Nat)) :
    (initialHuffmanForest input).length = input.length :=
  initialHuffmanForest_length input

example {α : Type 1} (heap : MinHeap HuffmanPriority)
    (forest : List (HuffmanWorkItem α)) :
    (TimeM.huffmanHeapOfForestFrom heap forest).ret =
        forest.foldl (fun heap item => heap.push item.priority) heap ∧
      (TimeM.huffmanHeapOfForestFrom heap forest).ret.data.size =
        heap.data.size + forest.length ∧
      (TimeM.huffmanHeapOfForestFrom heap forest).time.1 +
          (TimeM.huffmanHeapOfForestFrom heap forest).time.2 ≤
        forest.length * (2 * Nat.log2 (heap.data.size + forest.length)) :=
  ⟨TimeM.ret_huffmanHeapOfForestFrom heap forest,
    TimeM.huffmanHeapOfForestFrom_data_size heap forest,
    TimeM.events_huffmanHeapOfForestFrom_le heap forest⟩

example {α : Type 1} (forest : List (HuffmanWorkItem α)) :
    (TimeM.huffmanHeapOfForest forest).ret = huffmanHeapOfForest forest ∧
      (TimeM.huffmanHeapOfForest forest).ret.data.size = forest.length ∧
      (TimeM.huffmanHeapOfForest forest).time.1 +
          (TimeM.huffmanHeapOfForest forest).time.2 ≤
        forest.length * (2 * Nat.log2 forest.length) :=
  ⟨TimeM.ret_huffmanHeapOfForest forest, TimeM.huffmanHeapOfForest_data_size forest,
    TimeM.events_huffmanHeapOfForest_le forest⟩

example (heap : MinHeap HuffmanPriority) :
    (TimeM.huffmanExtractTwoMin? heap).ret = extractTwoMin? heap ∧
      (TimeM.huffmanExtractTwoMin? heap).time.1 +
          (TimeM.huffmanExtractTwoMin? heap).time.2 ≤
        6 * Nat.log2 heap.data.size + 2 :=
  ⟨TimeM.ret_huffmanExtractTwoMin? heap, TimeM.events_huffmanExtractTwoMin_le heap⟩

example {α : Type 1} (fuel nextSerial : Nat) (heap : MinHeap HuffmanPriority)
    (table : Array (Option (HuffmanWorkItem α))) :
    (TimeM.huffmanLoop fuel nextSerial heap table).ret =
        huffmanLoop fuel nextSerial heap table ∧
      (TimeM.huffmanLoop fuel nextSerial heap table).time.1 +
          (TimeM.huffmanLoop fuel nextSerial heap table).time.2 ≤
        fuel * (8 * Nat.log2 heap.data.size + 2) +
          (3 * Nat.log2 heap.data.size + 1) :=
  ⟨TimeM.ret_huffmanLoop fuel nextSerial heap table,
    TimeM.events_huffmanLoop_le fuel nextSerial heap table⟩

example {α : Type 1} [DecidableEq α] (input : List (α × Nat)) :
    (TimeM.huffman input).ret = huffman input ∧
      (TimeM.huffman input).time.1 + (TimeM.huffman input).time.2 ≤
        (input.length + 1) * (10 * Nat.log2 input.length + 2) :=
  ⟨TimeM.ret_huffman input, TimeM.events_huffman_le input⟩

private def populated : List (Nat × Nat) :=
  [(0, 5), (1, 9), (2, 12), (3, 13), (4, 16), (5, 45)]

#guard (TimeM.huffmanHeapOfForest (initialHuffmanForest populated)).time == (5, 0)

#guard (TimeM.huffmanHeapOfForest (initialHuffmanForest populated)).ret.data ==
  (huffmanHeapOfForest (initialHuffmanForest populated)).data

#guard (TimeM.huffman populated).time == (25, 17)

#guard (TimeM.huffman populated).ret == huffman populated

#guard (TimeM.huffman [(10, 1), (20, 1), (30, 1)]).time == (4, 4)

#guard (TimeM.huffman [(7, 0)]).time == (0, 0)

#guard (TimeM.huffman [(7, 0)]).ret == some (.leaf 7 0)

-- This is heap cost only; the excluded duplicate check still runs before the failure.
#guard (TimeM.huffman [(1, 2), (1, 3)]).time == (0, 0)

#guard (TimeM.huffman [(1, 2), (1, 3)]).ret == none

private def threePriorities : MinHeap HuffmanPriority :=
  MinHeap.empty.push ⟨1, 0⟩ |>.push ⟨2, 1⟩ |>.push ⟨3, 2⟩

#guard (TimeM.huffmanExtractTwoMin? threePriorities).time == (1, 3)

-- The empty table makes the loop fail, but it doesn't erase the two extractions.
#guard (TimeM.huffmanLoop 1 3 threePriorities
  (#[] : Array (Option (HuffmanWorkItem Nat)))).time == (1, 3)

#guard (TimeM.huffmanLoop 1 3 threePriorities
  (#[] : Array (Option (HuffmanWorkItem Nat)))).ret == none

end Cslib.Algorithms.Lean.HuffmanHeapCostTests
