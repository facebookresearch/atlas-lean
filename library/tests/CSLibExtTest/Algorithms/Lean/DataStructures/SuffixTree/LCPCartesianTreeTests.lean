/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.SuffixTree.LCPCartesianTree

/-! # Tests for the suffix tree as a Cartesian tree of the LCP array -/

namespace CSLibExtTest.Algorithms.Lean.DataStructures.SuffixTree.LCPCartesianTreeTests

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.SuffixTree

-- The suffix tree of `ab$`, written `1 2 0`.
private def abTree : RadixTrie ℕ ℕ :=
  .node none [([0], .node (some 2) []), ([1, 2, 0], .node (some 0) []),
    ([2, 0], .node (some 1) [])]

private theorem isSuffixTree_abTree : IsSuffixTree [1, 2, 0] abTree where
  valid := by
    refine .node (by simp) (by simp) ?_ ?_
    · simpa using ⟨.node (by simp) (by simp) (by simp) (by simp),
        .node (by simp) (by simp) (by simp) (by simp),
        .node (by simp) (by simp) (by simp) (by simp)⟩
    · simpa using ⟨RadixTrie.rootCompact_some 2 [], RadixTrie.rootCompact_some 0 [],
        RadixTrie.rootCompact_some 1 []⟩
  ordered := .node (by simp)
    (by simpa using ⟨.node .nil (by simp), .node .nil (by simp), .node .nil (by simp)⟩)
  mem_entries w i := by
    simp only [abTree, RadixTrie.entries, RadixTrie.entries.childEntries, List.map_cons,
      List.map_nil, List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq, List.length_cons, List.length_nil]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    · rintro ⟨hi, rfl⟩
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      all_goals simp

-- Its shape is the Cartesian tree of the LCP array: one node of letter depth `0`.
example : HasLetterDepths 0 abTree (CartesianTree.buildAllMinima
    (SuffixArray.lcpArray [1, 2, 0]) (SuffixArray.suffixArray [1, 2, 0])) :=
  (isSuffixTree_abTree.hasLetterDepths (x := [1, 2]) (a := 0) rfl (by simp)).1 (by simp)

-- A one-letter text: the root has a single leaf, and the LCP array is empty.
example {t : RadixTrie ℕ ℕ} (h : IsSuffixTree [5] t) :
    HasLetterDepths 0 t (.node 0 [.leaf 0]) := by
  have h1 : SuffixArray.suffixArray [5] = [0] :=
    List.perm_singleton.mp (SuffixArray.suffixArray_perm [5])
  have h2 : SuffixArray.lcpArray [5] = [] := by
    rw [SuffixArray.lcpArray, h1]
    rfl
  have h3 := (h.hasLetterDepths (x := []) (a := 5) rfl (by simp)).2 rfl
  rw [h1, h2] at h3
  exact h3

-- Any two suffix trees of a text are equal.
example {t : RadixTrie ℕ ℕ} (h : IsSuffixTree [1, 2, 0] t) : t = abTree :=
  h.unique isSuffixTree_abTree

-- Letter depths are not arbitrary: the key of an internal node is its letter depth.
example {t : RadixTrie ℕ ℕ} {d m : ℕ} {cs : List (CartesianTree.MultiwayTree ℕ ℕ)}
    (h : HasLetterDepths d t (.node m cs)) : m = d := by
  cases h with
  | node => rfl

end CSLibExtTest.Algorithms.Lean.DataStructures.SuffixTree.LCPCartesianTreeTests
