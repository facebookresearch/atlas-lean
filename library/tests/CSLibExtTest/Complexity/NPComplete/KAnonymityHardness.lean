/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.KAnonymityHardness

/-! # Tests for the reduction to k-anonymity -/

namespace CSLibExtTest.Complexity.NPComplete.KAnonymityHardness

open MetaMathlibExt.Complexity.NPComplete.KAnonymity
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (cliqueToDensest)

-- Exactly three rows can show the zero in the edge column.
example : table 3 2 1 [(0, 1)] = (2, [[1, 1], [2, 2], [3, 0], [4, 0], [5, 0], [6, 6]], 3, 9) := by
  decide

example : kAnonymityDec (bitEncode (table 3 2 1 [(0, 1)])) = true := by
  simp only [kAnonymityDec, bitDecode_bitEncode, decide_eq_true_eq, table_wf, true_and]
  exact table_complete (n := 2) (by decide)
    ⟨{0, 1}, by simp, by decide, [(0, 1)], List.Sublist.refl _, by decide, by simp⟩

-- One fewer zero in the edge column is not enough to form a class of size three.
example : kAnonymityDec (bitEncode (table 3 1 1 [(0, 1)])) = false := by
  have h : ¬ KAnonymityFeasible (table 3 1 1 [(0, 1)]) := by
    intro hf
    obtain ⟨S, _, hc, fs, hs, ht, he⟩ :=
      table_sound (n := 2) (by decide) (by decide) (by decide) (by decide) (by simp) hf
    change S.card = 1 at hc
    change 1 ≤ fs.length at ht
    obtain ⟨e, hem⟩ := List.exists_mem_of_ne_nil fs (List.ne_nil_of_length_pos ht)
    obtain rfl : e = (0, 1) := List.mem_singleton.mp (hs.subset hem)
    obtain ⟨h₀, h₁⟩ := he _ hem
    have : 1 < S.card := Finset.one_lt_card.mpr ⟨0, h₀, 1, h₁, by decide⟩
    omega
  simp [kAnonymityDec, h]

-- Empty clique, impossible clique size, missing edge and malformed input.
example : reduce (encodeKG 0 0 []) = bitEncode (table 2 0 0 []) := by
  rw [reduce, graphData, cliqueToDensest, decodeKG_encodeKG]
  simp only [show ([] : List Bool).length = (pairs 0).length by decide, ite_true,
    bitDecode_bitEncode, Option.elim_some, id_eq]
  rfl

example : reduce (encodeKG 1 0 []) = [] := by decide
example : reduce (encodeKG 2 2 [false]) = [] := by decide
example : reduce (encodeKG 2 2 []) = [] := by decide
example : reduce [] = [] := by decide

end CSLibExtTest.Complexity.NPComplete.KAnonymityHardness
