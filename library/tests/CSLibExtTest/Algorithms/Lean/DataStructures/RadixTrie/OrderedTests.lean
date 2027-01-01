/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.RadixTrie.Ordered
import Mathlib.Data.Nat.Basic

/-! # Tests for radix tries with ordered children -/

namespace CSLibExtTest.Algorithms.Lean.DataStructures.RadixTrie.OrderedTests

open Cslib.Algorithms.Lean

private def forward : RadixTrie ℕ ℕ :=
  .node none [([1], .node (some 0) []), ([2], .node (some 1) [])]

private def backward : RadixTrie ℕ ℕ :=
  .node none [([2], .node (some 1) []), ([1], .node (some 0) [])]

private theorem ordered_forward : forward.Ordered :=
  .node (by simp) (by simpa using ⟨.node .nil (by simp), .node .nil (by simp)⟩)

example : ¬ backward.Ordered := by
  rintro ⟨heads, -⟩
  simp at heads

-- The two tries have the same entries, so only the order of the children tells them apart.
example : ∀ k b, (k, b) ∈ forward.entries ↔ (k, b) ∈ backward.entries := by
  intro k b
  simp only [forward, backward, RadixTrie.mem_entries_node_iff, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false]
  constructor
  · rintro (⟨-, h⟩ | ⟨l, c, ks, h, h'⟩)
    · simp at h
    · exact .inr ⟨l, c, ks, h.symm, h'⟩
  · rintro (⟨-, h⟩ | ⟨l, c, ks, h, h'⟩)
    · simp at h
    · exact .inr ⟨l, c, ks, h.symm, h'⟩

-- A valid ordered trie with the entries of `forward` is `forward`.
example {t : RadixTrie ℕ ℕ} (ht : t.Valid) (ot : t.Ordered)
    (h : ∀ k b, (k, b) ∈ t.entries ↔ (k, b) ∈ forward.entries) : t = forward :=
  ht.eq_of_mem_entries_iff (.node (by simp) (by simp)
    (by simpa using ⟨.node (by simp) (by simp) (by simp) (by simp),
      .node (by simp) (by simp) (by simp) (by simp)⟩)
    (by simpa using ⟨RadixTrie.rootCompact_some 0 [], RadixTrie.rootCompact_some 1 []⟩))
    ot ordered_forward h

end CSLibExtTest.Algorithms.Lean.DataStructures.RadixTrie.OrderedTests
