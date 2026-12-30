/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.HuffmanTwoQueueWordRAM

/-! # Tests for the two-queue Huffman construction on the word-RAM -/

namespace Cslib.Algorithms.Lean.HuffmanTwoQueueWordRAMTests

open Cslib.Computability.Machines.WordRAM

/-! The hypotheses on width and memory hold for a logarithmic word width. -/

private def width (m : ℕ) : ℕ := Nat.log2 (7 * m) + 1

private theorem width_bounds (m : ℕ) : 7 * m ≤ 7 * m ∧ 7 * m ≤ 2 ^ width m :=
  ⟨le_rfl, Nat.lt_log2_self.le⟩

private theorem width_fineGrained : FineGrainedWidth width := by
  rw [fineGrainedWidth_iff]
  refine ⟨5, 2, fun m hm => ?_⟩
  have h₁ : 1 ≤ Nat.log2 m := (Nat.le_log2 (by omega)).mpr (by omega)
  have h₂ : Nat.log2 (7 * m) < Nat.log2 m + 1 + 3 := by
    rw [Nat.log2_lt (by omega), Nat.pow_add]
    have := @Nat.lt_log2_self m
    omega
  rw [width]
  omega

/-! At this width a single program builds the tree of every weighted alphabet in linear time. -/

example : ∃ (program : List Instruction) (C : ℕ), ∀ input : List (ℕ × ℕ), input ≠ [] →
    (∀ x ∈ input, x.2 < 2 ^ width (input.length + 1)) →
    ∃ tree, twoQueueHuffman input = some tree ∧
      BuildsHuffmanTree program width (7 * ·) input (C * input.length) tree := by
  obtain ⟨-, -, ⟨program, C, h⟩, -⟩ := twoQueueHuffman_construction
  exact ⟨program, C, h width (7 * ·) width_bounds ℕ⟩

/-! For distinct symbols with sorted weights this is the tree of `huffman`. -/

example (input : List (Fin 9 × ℕ)) (hne : input ≠ []) (hnodup : (input.map Prod.fst).Nodup)
    (hsorted : (input.map Prod.snd).Pairwise (· ≤ ·))
    (hwords : ∀ x ∈ input, x.2 < 2 ^ width (input.length + 1)) :
    ∃ (program : List Instruction) (C : ℕ) (tree : HuffmanTree (Fin 9)),
      huffman input = some tree ∧
        BuildsHuffmanTree program width (7 * ·) input (C * input.length) tree := by
  obtain ⟨-, -, ⟨program, C, h⟩, -⟩ := twoQueueHuffman_construction
  obtain ⟨tree, htree, hbuilds⟩ := h width (7 * ·) width_bounds _ input hne hwords
  exact ⟨program, C, tree, (twoQueueHuffman_eq_huffman hnodup hsorted).symm.trans htree, hbuilds⟩

/-! The machine input, and a linked tree in memory: pointer 5 denotes a fork whose subtrees are the
second and the first leaf. A pointer to a cell that is neither a leaf nor a fork denotes no such
tree. -/

private def pair : List (Bool × ℕ) := [(true, 3), (false, 8)]

example : huffmanWords pair = [2, 3, 8] := by rfl

private def memory : State 4 7 where
  pc := 0
  reg _ := 0
  mem a := [5, 3, 8, 0, 0, 2, 1][a]

private def pairTree : HuffmanTree Bool := .fork (.leaf false 8) (.leaf true 3)

example : pairTree.StoredAt pair memory 5 := by
  refine ⟨by decide, by decide, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩

example : ¬pairTree.StoredAt pair memory 2 := fun h => absurd h.1 (by decide)

example : ¬pairTree.StoredAt pair memory 6 := fun ⟨_, h, _⟩ => absurd h (by decide)

example : ¬(HuffmanTree.leaf true 3).StoredAt pair memory 0 := fun h => absurd h.1 (by decide)

end Cslib.Algorithms.Lean.HuffmanTwoQueueWordRAMTests
