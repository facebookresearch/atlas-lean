/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetPureThreeDirMemNP
import Mathlib.Tactic.FinCases

/-! # INDEPENDENT SET on PURE-3-DIR graphs: membership and boundary cases -/

namespace CSLibExtTest.Complexity.NPComplete.IndependentSetPureThreeDirMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IndependentSetPureThreeDir
open MetaMathlibExt.Complexity.NPComplete.TriangleFreeIndependentSet
  (TriangleFreeIndependentSetInstance Graph)

example : independentSetPureThreeDirDec ∈ Cslib.Complexity.NP := independentSetPureThreeDir_mem_NP

example : independentSetPureThreeDirDec [] = false := by
  have hd : bitDecode (α := TriangleFreeIndependentSetInstance) [] = none := rfl
  simp [independentSetPureThreeDirDec, hd]

example (n : ℕ) : independentSetPureThreeDirDec
    (bitEncode ((n, [], 0) : TriangleFreeIndependentSetInstance)) = false := by
  simp [independentSetPureThreeDirDec, bitDecode_bitEncode, WellFormed]

-- No vertex occurs in the input edge list. Repeated slope values are allowed.
example (n : ℕ) (hn : 0 < n) : independentSetPureThreeDirDec
    (bitEncode ((n, [], n) : TriangleFreeIndependentSetInstance)) = true := by
  have disj (u v : Fin n) (hne : u ≠ v) :
      SimpleGraph.Segment (0, u.val) (1, u.val) ∩
        SimpleGraph.Segment (0, v.val) (1, v.val) = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty]
    rintro ⟨p, ⟨t, -, -, -, h⟩, ⟨s, -, -, -, k⟩⟩
    simp only [sub_self, mul_zero, add_zero] at h k
    exact hne (Fin.ext (Nat.cast_injective (R := ℝ) (h.symm.trans k)))
  simp only [independentSetPureThreeDirDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp, ?_, hn, le_rfl⟩, Finset.univ, by simp, ?_⟩
  · refine ⟨fun _ => 0, fun v => (0, v.val), fun v => (1, v.val), fun _ => 0,
      by simp, fun u v h _ => disj u v h, fun u v h => ?_⟩
    simp [Graph, Cslib.Complexity.Karp.edgeGraph, disj u v h]
  · intro u _ v _ _
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]

-- A shared endpoint counts as an intersection, regardless of the edge orientation.
example : independentSetPureThreeDirDec
    (bitEncode ((2, [(1, 0)], 1) : TriangleFreeIndependentSetInstance)) = true := by
  simp only [independentSetPureThreeDirDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by decide, ?_, by decide, by decide⟩, {0}, by decide, ?_⟩
  · refine ⟨fun i => i.val, fun _ => (0, 0), fun v => (1, v.val), fun v => ⟨v.val, by omega⟩,
      by simp, ?_, ?_⟩
    · intro u v h he
      exact (h (Fin.ext (Nat.cast_injective (R := ℝ) he))).elim
    · intro u v h
      constructor
      · intro _
        exact ⟨(0, 0), ⟨0, le_rfl, by norm_num, by simp, by simp⟩,
          ⟨0, le_rfl, by norm_num, by simp, by simp⟩⟩
      · intro _
        fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  · intro u hu v hv h
    simp at hu hv
    exact (h (hu.trans hv.symm)).elim

-- Four pairwise intersecting segments would require four distinct directions.
private abbrev clique : TriangleFreeIndependentSetInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 1)

example : independentSetPureThreeDirDec (bitEncode clique) = false := by
  have adj : ∀ u v : Fin 4, u ≠ v → (Graph clique).Adj u v := by
    unfold Graph Cslib.Complexity.Karp.edgeGraph
    decide
  simp only [independentSetPureThreeDirDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, ⟨s, a, b, c, -, hp, he⟩, -⟩, -⟩
  have hc : Function.Injective c := by
    intro u v huv
    by_contra h
    exact ((he u v h).mp (adj u v h)).ne_empty (hp u v h (congrArg s huv))
  have := Fintype.card_le_of_injective c hc
  simp [clique] at this

end CSLibExtTest.Complexity.NPComplete.IndependentSetPureThreeDirMemNP
