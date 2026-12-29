/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.HuffmanTwoQueue
public meta import CSLibExt.Algorithms.Lean.Greedy.HuffmanTwoQueue

/-! # Two-queue Huffman tests -/

public section

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.privateModule false

namespace Cslib.Algorithms.Lean.HuffmanTwoQueueTests

open HuffmanTwoQueue

#guard huffmanTwoQueue ([] : List (Nat × Nat)) == none
#guard huffmanTwoQueue [(7, 0)] == some (.leaf 7 0)

-- Blanchette's two worked examples, with their known optimum costs.
#guard (huffmanTwoQueue [('c', 1), ('d', 1), ('b', 2), ('a', 4)]).map
  HuffmanTree.weightedPathLength == some 14
#guard (huffmanTwoQueue [('z', 2), ('d', 3), ('f', 5), ('s', 7), ('e', 11)]).map
  HuffmanTree.weightedPathLength == some 60

-- A merged tree wins a tie against the leaf head, unlike the heap construction.
#guard huffmanTwoQueue [(10, 1), (20, 1), (30, 2)] ==
  some (.fork (.fork (.leaf 10 1) (.leaf 20 1)) (.leaf 30 2))

-- Zero weights and duplicate symbols remain admissible.
#guard (huffmanTwoQueue [(10, 0), (20, 0), (30, 1)]).map
  HuffmanTree.weightedPathLength == some 1
#guard (huffmanTwoQueue [(1, 1), (1, 2)]).isSome

-- Enough merged items to force a queue reversal.
#guard (huffmanTwoQueue [(0,1),(1,1),(2,2),(3,3),(4,5),(5,8),(6,13)]).map
  HuffmanTree.weightedPathLength == some 78
#guard huffmanTwoQueueCost [(0,1),(1,1),(2,2),(3,3),(4,5),(5,8),(6,13)] ≤ 29

example {input : List (Nat × Nat)}
    (hsorted : input.Pairwise (fun a b => a.2 ≤ b.2)) (hne : input ≠ []) :
    ∃ tree, huffmanTwoQueue input = some tree ∧ tree.Admissible input ∧
      (∀ competitor : HuffmanTree Nat, competitor.Admissible input →
        tree.weightedPathLength ≤ competitor.weightedPathLength) ∧
      huffmanTwoQueueCost input ≤ 4 * input.length + 1 :=
  huffmanTwoQueue_correct hsorted hne

example {input : List (Nat × Nat)}
    (hsorted : input.Pairwise (fun a b => a.2 ≤ b.2)) (hne : input ≠ []) :
    huffmanTwoQueueCost input ≤ 4 * input.length + 1 :=
  huffmanTwoQueueCost_linear hsorted hne

end Cslib.Algorithms.Lean.HuffmanTwoQueueTests
