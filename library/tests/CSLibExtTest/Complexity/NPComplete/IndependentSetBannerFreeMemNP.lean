/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IndependentSetBannerFreeMemNP

/-! # INDEPENDENT SET on banner-free graphs: membership and boundary cases -/

namespace CSLibExtTest.Complexity.NPComplete.IndependentSetBannerFreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.IndependentSetBannerFree
open MetaMathlibExt.Complexity.NPComplete.TriangleFreeIndependentSet
  (TriangleFreeIndependentSetInstance Graph TriangleFreeIndependentSetFeasible)

example : independentSetBannerFreeDec ∈ Cslib.Complexity.NP := independentSetBannerFree_mem_NP

-- An undecodable bit string is rejected.
example : independentSetBannerFreeDec [] = false := by
  have hd : bitDecode (α := TriangleFreeIndependentSetInstance) [] = none := rfl
  simp [independentSetBannerFreeDec, hd]

-- All vertices may be isolated, even when the vertex count is large relative to the input.
example (n : ℕ) (hn : 0 < n) : independentSetBannerFreeDec
    (bitEncode ((n, [], n) : TriangleFreeIndependentSetInstance)) = true := by
  simp only [independentSetBannerFreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp, ?_, hn, le_rfl⟩, Finset.univ, by simp, ?_⟩
  · rintro ⟨f⟩
    have h : graphP.Adj 0 1 := by
      unfold graphP Cslib.Complexity.Karp.edgeGraph
      decide
    have h' := f.map_rel_iff.mpr h
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h'
  · intro u _ v _ _
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]

-- A bound larger than the vertex count is rejected, including when `n = 0`.
example (n k : ℕ) (E : List (ℕ × ℕ)) (h : n < k) : independentSetBannerFreeDec
    (bitEncode ((n, E, k) : TriangleFreeIndependentSetInstance)) = false := by
  simp only [independentSetBannerFreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, -, -, hkn⟩, -⟩
  exact Nat.not_le.mpr h hkn

-- The path `0 - 1 - 2`, with one descending edge and one ascending edge, and `K = 2`.
private abbrev path : TriangleFreeIndependentSetInstance := (3, [(1, 0), (1, 2)], 2)

-- Three vertices are too few for an induced banner, and `{0, 2}` is independent.
example : independentSetBannerFreeDec (bitEncode path) = true := by
  have hw : WellFormed path := by
    refine ⟨by decide, fun ⟨f⟩ => ?_, by decide, by decide⟩
    have h := Fintype.card_le_of_injective f f.injective
    simp at h
  have hf : TriangleFreeIndependentSetFeasible path := by
    refine ⟨{0, 2}, by decide, ?_⟩
    intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    · exact absurd rfl huv
  simp [independentSetBannerFreeDec, bitDecode_bitEncode, hw, hf]

-- The bound `K = 0` is malformed.
example : independentSetBannerFreeDec
    (bitEncode ((3, [(1, 0), (1, 2)], 0) : TriangleFreeIndependentSetInstance)) = false := by
  simp only [independentSetBannerFreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, -, h, -⟩, -⟩
  exact absurd h (by decide)

-- The path has no independent set of three vertices.
example : independentSetBannerFreeDec
    (bitEncode ((3, [(1, 0), (1, 2)], 3) : TriangleFreeIndependentSetInstance)) = false := by
  simp only [independentSetBannerFreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, s, hs, hind⟩
  have hu : s = Finset.univ := Finset.eq_univ_of_card s (le_antisymm (Finset.card_le_univ s)
    (by simpa using hs))
  subst hu
  exact hind (Finset.mem_coe.mpr (Finset.mem_univ 0)) (Finset.mem_coe.mpr (Finset.mem_univ 1))
    (by decide) (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])

-- The banner itself is excluded although it has an independent set of two vertices.
example : independentSetBannerFreeDec (bitEncode ((5, [(0, 1), (0, 2), (1, 3), (2, 3), (2, 4)], 2) :
    TriangleFreeIndependentSetInstance)) = false := by
  simp only [independentSetBannerFreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, h, -⟩, -⟩
  exact h ⟨⟨Function.Embedding.refl _, Iff.rfl⟩⟩

end CSLibExtTest.Complexity.NPComplete.IndependentSetBannerFreeMemNP
