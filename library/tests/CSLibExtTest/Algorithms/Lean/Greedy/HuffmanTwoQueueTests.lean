/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.HuffmanTwoQueue
public meta import CSLibExt.Algorithms.Lean.Greedy.HuffmanTwoQueue

/-! # Tests for the two-queue Huffman construction -/

public section

namespace Cslib.Algorithms.Lean.HuffmanTwoQueueTests

/-! Equal and zero weights are accepted, and on sorted inputs with distinct symbols the tree is the
one of `huffman`. -/

private def ties : List (Fin 6 × ℕ) := [(3, 0), (0, 1), (5, 1), (1, 2), (4, 2), (2, 4)]

#guard twoQueueHuffman ties == huffman ties
#guard (twoQueueHuffman ties).isSome
#guard (twoQueueHuffman ties).map HuffmanTree.weightedPathLength == some 23

example : twoQueueHuffman ties = huffman ties :=
  twoQueueHuffman_eq_huffman (by decide) (by decide)

/-! The second queue after each step: it is sorted, and the front of the first queue is removed on
equal weights. -/

private def secondQueue (k : ℕ) (weights : List ℕ) : Option (List ℕ) :=
  (twoQueueRun? id (· + ·) k weights []).map Prod.snd

#guard secondQueue 1 [1, 1, 2, 2, 4] == some [2]
#guard secondQueue 2 [1, 1, 2, 2, 4] == some [2, 4]
#guard secondQueue 3 [1, 1, 2, 2, 4] == some [4, 6]
#guard secondQueue 4 [1, 1, 2, 2, 4] == some [10]
#guard secondQueue 5 [1, 1, 2, 2, 4] == none

/-! A single leaf is returned as it is, and the empty list has no tree. -/

#guard twoQueueHuffman [(7, 3)] == some (HuffmanTree.leaf 7 3)
#guard twoQueueHuffman ([] : List (ℕ × ℕ)) == none

/-! Without the order hypothesis the construction still runs, but its tree need not be optimal. -/

private def unsorted : List (Fin 3 × ℕ) := [(0, 5), (1, 1), (2, 1)]

#guard (twoQueueHuffman unsorted).map HuffmanTree.weightedPathLength == some 13
#guard (huffman unsorted).map HuffmanTree.weightedPathLength == some 9

/-! With a repeated symbol `huffman` fails, while the two-queue tree is still optimal. -/

private def repeated : List (Fin 2 × ℕ) := [(0, 1), (0, 1), (1, 2)]

#guard huffman repeated == none
#guard (twoQueueHuffman repeated).isSome

example : ∃ tree, twoQueueHuffman repeated = some tree ∧ tree.Admissible repeated ∧
    ∀ competitor : HuffmanTree (Fin 2), competitor.Admissible repeated →
      tree.weightedPathLength ≤ competitor.weightedPathLength :=
  twoQueueHuffman_optimal (by decide) (by decide)

/-! Real weights. -/

example : ∃ tree : HuffmanWeightTree,
    twoQueue? HuffmanWeightTree.totalWeight HuffmanWeightTree.fork
      ([0, 1 / 2, 1 / 2].map HuffmanWeightTree.leaf) = some tree ∧
    tree.weights = ([0, 1 / 2, 1 / 2] : List ℝ) ∧
    ∀ competitor : HuffmanWeightTree, competitor.weights = ([0, 1 / 2, 1 / 2] : List ℝ) →
      tree.pathCost ≤ competitor.pathCost :=
  twoQueue?_weightTree_optimal (by simp) (by simp) (by simp)

end Cslib.Algorithms.Lean.HuffmanTwoQueueTests
