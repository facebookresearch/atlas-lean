/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChinesePostmanMixedGraphsHardness

/-! # Tests for the reduction to CHINESE POSTMAN FOR MIXED GRAPHS -/

open MetaMathlibExt.Complexity.NPComplete.ChinesePostmanMixedGraphs
open MetaMathlibExt.BitstringEncoding Cslib.CookLevin

-- The empty formula and a formula containing an empty clause give opposite answers.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    chinesePostmanMixedGraphsDec (f (encodeCNF [])) = true ∧
    chinesePostmanMixedGraphsDec (f (encodeCNF [[]])) = false := by
  obtain ⟨f, hp, he⟩ := satDec_polyManyOneRed_chinesePostmanMixedGraphs
  refine ⟨f, hp, ?_⟩
  rw [← he, ← he]
  unfold satDec
  refine ⟨ite_eq_left ⟨[], rfl, fun _ => false, by simp⟩, ite_eq_right ?_⟩
  rintro ⟨φ, hφ, v, hv⟩
  obtain rfl := encodeCNF_injective hφ
  simpa using hv [] (by simp)

-- Equal triples have different switches; only one of them needs to be selected.
example : chinesePostmanMixedGraphsDec (bitEncode
    (network 1 ([(0, 0, 0), (0, 0, 0)] : List Triple).zipIdx)) = true := by
  have hw := wellFormed_network 1 [(0, 0, 0), (0, 0, 0)] (by decide)
    (by simp [MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching.WellFormed])
  simp only [chinesePostmanMixedGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨hw, of_matching _ _ hw ⟨[(0, 0, 0)], List.sublist_cons_of_sublist _ (.refl _), rfl,
    ?_, ?_, ?_⟩⟩ <;> simp [ExistsUnique]

-- Both triples use the same middle coordinate, leaving the other one uncovered.
example : chinesePostmanMixedGraphsDec (bitEncode
    (network 2 ([(0, 0, 0), (1, 0, 1)] : List Triple).zipIdx)) = false := by
  simp only [chinesePostmanMixedGraphsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, hf⟩
  obtain ⟨m, hm, _, _, hy, _⟩ := to_matching _ _ hw hf
  obtain ⟨t, ⟨ht, eq⟩, _⟩ := hy 1 (by decide)
  have h := hm.subset ht
  simp at h
  rcases h with rfl | rfl <;> contradiction
