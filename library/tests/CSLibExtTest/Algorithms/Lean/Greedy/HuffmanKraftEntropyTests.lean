/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.HuffmanKraftEntropy
public meta import CSLibExt.Algorithms.Lean.Greedy.HuffmanKraftEntropy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

public section

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.privateModule false

namespace Cslib.Algorithms.Lean.HuffmanKraftEntropyTests

/-! Kraft's equality, including the two hypotheses that look removable but are not:
distinct leaf symbols for a tree, and two symbols for the emitted code. -/

example {tree : HuffmanTree (Fin 3)} (h : huffman [(0, 2), (1, 1), (2, 1)] = some tree) :
    ([(0, 2), (1, 1), (2, 1)].map
        fun pair => (1 : ℝ) / (2 : ℝ) ^
          ((tree.pathCode? pair.1).map List.length).getD 0).sum = 1 :=
  huffman_kraft_sum_pathLengths_eq_one h

example {tree : HuffmanTree (Fin 3)} (h : huffman [(0, 2), (1, 1), (2, 1)] = some tree) :
    ([(0, 2), (1, 1), (2, 1)].map
        fun pair => (1 : ℝ) / (2 : ℝ) ^
          ((tree.code? pair.1).map List.length).getD 0).sum = 1 :=
  huffman_kraft_sum_codeLengths_eq_one h (by decide)

/-- Zero weights still give a full tree. -/
example {tree : HuffmanTree Bool} (h : huffman [(false, 0), (true, 0)] = some tree) :
    ([(false, 0), (true, 0)].map
        fun pair => (1 : ℝ) / (2 : ℝ) ^
          ((tree.code? pair.1).map List.length).getD 0).sum = 1 :=
  huffman_kraft_sum_codeLengths_eq_one h (by decide)

/-- A repeated leaf symbol breaks the tree version: the path lookup resolves both leaves
labelled `false` to the shallower one, so the sum is `1/2 + 1/2 + 1/4`. -/
example :
    ((HuffmanTree.fork (.leaf false 1) (.fork (.leaf false 1) (.leaf true 1))).weightedLeaves.map
        fun pair => (1 : ℝ) / (2 : ℝ) ^
          (((HuffmanTree.fork (.leaf false 1)
              (.fork (.leaf false 1) (.leaf true 1))).pathCode? pair.1).map
            List.length).getD 0).sum = 5 / 4 := by
  norm_num [HuffmanTree.weightedLeaves, HuffmanTree.pathCode?]

/-- One symbol: the path sum is one, and the emitted one-bit codeword makes the code sum
a half. -/
example {tree : HuffmanTree Unit} (h : huffman [((), 5)] = some tree) :
    ([((), 5)].map
        fun pair => (1 : ℝ) / (2 : ℝ) ^
          ((tree.pathCode? pair.1).map List.length).getD 0).sum = 1 :=
  huffman_kraft_sum_pathLengths_eq_one h

example :
    ([((), 5)].map
        fun pair => (1 : ℝ) / (2 : ℝ) ^
          (((HuffmanTree.leaf () 5).code? pair.1).map List.length).getD 0).sum = 1 / 2 := by
  norm_num [HuffmanTree.code?]

/-! The entropy bounds on inputs where the entropy can be computed exactly. -/

private def twoEqual : List (Bool × Nat) := [(false, 1), (true, 1)]

private def oneSymbol : List (Unit × Nat) := [((), 5)]

private theorem entropy_two :
    -(twoEqual.map fun pair =>
          (pair.2 : ℝ) / ((twoEqual.map Prod.snd).sum : ℝ) *
            Real.log ((pair.2 : ℝ) / ((twoEqual.map Prod.snd).sum : ℝ))).sum /
        Real.log 2 = 1 := by
  have hlog : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have hne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  simp only [twoEqual, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [hlog, hne]
  field_simp
  ring

#guard (huffman twoEqual).map HuffmanTree.weightedPathLength == some 2

/-- Two equally weighted symbols have entropy one bit, and Huffman meets the lower bound. -/
example {tree : HuffmanTree Bool} (h : huffman twoEqual = some tree) :
    (1 : ℝ) ≤ (tree.weightedPathLength : ℝ) / 2 ∧
      (tree.weightedPathLength : ℝ) / 2 < 2 ∧
      (1 : ℝ) ≤ (tree.encodedLength : ℝ) / 2 ∧ (tree.encodedLength : ℝ) / 2 ≤ 2 := by
  have hpath := huffman_weightedPathLength_entropy_sandwich h (by decide)
  have henc := huffman_encodedLength_entropy_sandwich h (by decide)
  rw [entropy_two] at hpath henc
  norm_num [twoEqual] at hpath henc ⊢
  exact ⟨hpath.1, hpath.2, henc.1, henc.2⟩

private theorem entropy_one :
    -(oneSymbol.map fun pair =>
          (pair.2 : ℝ) / ((oneSymbol.map Prod.snd).sum : ℝ) *
            Real.log ((pair.2 : ℝ) / ((oneSymbol.map Prod.snd).sum : ℝ))).sum /
        Real.log 2 = 0 := by
  norm_num [oneSymbol]

/-- One symbol: the weighted path length per unit weight is the entropy, zero, while the
encoded length per unit weight is exactly entropy plus one. That is why the encoded upper
bound is not strict. -/
example {tree : HuffmanTree Unit} (h : huffman oneSymbol = some tree) :
    (tree.weightedPathLength : ℝ) / 5 = 0 ∧ (tree.encodedLength : ℝ) / 5 = 0 + 1 := by
  have hpath : (huffman oneSymbol).map HuffmanTree.weightedPathLength = some 0 := by
    decide +kernel
  have henc : (huffman oneSymbol).map HuffmanTree.encodedLength = some 5 := by
    decide +kernel
  rw [h] at hpath henc
  simp only [Option.map_some, Option.some.injEq] at hpath henc
  rw [hpath, henc]
  norm_num

example {tree : HuffmanTree Unit} (h : huffman oneSymbol = some tree) :
    (0 : ℝ) ≤ (tree.encodedLength : ℝ) / 5 ∧ (tree.encodedLength : ℝ) / 5 ≤ 0 + 1 := by
  have henc := huffman_encodedLength_entropy_sandwich h (by decide)
  rw [entropy_one] at henc
  norm_num [oneSymbol] at henc ⊢
  exact henc

/-! Positivity matters for the strict bound. With one symbol of positive weight and one of
weight zero the entropy is zero, and the weighted path length per unit weight is one. -/

example {tree : HuffmanTree Bool} (h : huffman [(false, 1), (true, 0)] = some tree) :
    ¬ (tree.weightedPathLength : ℝ) / 1 <
      -([(false, 1), (true, 0)].map fun pair =>
            (pair.2 : ℝ) / (([(false, 1), (true, 0)].map Prod.snd).sum : ℝ) *
              Real.log ((pair.2 : ℝ) / (([(false, 1), (true, 0)].map Prod.snd).sum : ℝ))).sum /
          Real.log 2 + 1 := by
  have hpath : (huffman [(false, 1), (true, 0)]).map HuffmanTree.weightedPathLength =
      some 1 := by
    decide +kernel
  rw [h] at hpath
  simp only [Option.map_some, Option.some.injEq] at hpath
  rw [hpath]
  norm_num

/-- A skewed positive input, where the total weight is not a power of two. -/
example {tree : HuffmanTree (Fin 3)} (h : huffman [(0, 10), (1, 3), (2, 2)] = some tree) :
    -([(0, 10), (1, 3), (2, 2)].map fun pair =>
          (pair.2 : ℝ) / (([(0, 10), (1, 3), (2, 2)].map Prod.snd).sum : ℝ) *
            Real.log ((pair.2 : ℝ) /
              (([(0, 10), (1, 3), (2, 2)].map Prod.snd).sum : ℝ))).sum /
        Real.log 2 ≤
      (tree.weightedPathLength : ℝ) / 15 := by
  have hsandwich := huffman_weightedPathLength_entropy_sandwich h (by decide)
  norm_num at hsandwich ⊢
  exact hsandwich.1

end Cslib.Algorithms.Lean.HuffmanKraftEntropyTests
