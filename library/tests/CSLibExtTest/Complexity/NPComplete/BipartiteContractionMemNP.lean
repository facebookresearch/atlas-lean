/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BipartiteContractionMemNP
import Mathlib.Tactic.FinCases

/-!
# Testing the contraction budget

The verifier supplied by NP membership must distinguish the same triangle with budgets one
and zero, and reject a malformed encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.BipartiteContractionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BipartiteContraction

private def triangle (k : ℕ) : BipartiteContractionInstance := (3, [(0, 1), (1, 2), (2, 0)], k)

private theorem adj (k : ℕ) {u v : Fin 3} (h : u ≠ v) : (Graph (triangle k)).Adj u v := by
  fin_cases u <;> fin_cases v <;> simp_all [Graph, triangle, Cslib.Complexity.Karp.edgeGraph]

private theorem one : bipartiteContractionDec (bitEncode (triangle 1)) = true := by
  simp only [bipartiteContractionDec, bitDecode_bitEncode, decide_eq_true_eq]
  let f (u : Fin 3) : Fin 2 := if u = 0 then 0 else 1
  refine ⟨by simp [WellFormed, triangle], 2, f, fun x => ?_, by decide,
    ⟨SimpleGraph.Coloring.mk id fun h => h.ne⟩⟩
  rw [SimpleGraph.connected_iff]
  constructor
  · intro u v
    by_cases h : u = v
    · subst v; rfl
    · exact SimpleGraph.Adj.reachable (adj 1 (fun he => h (Subtype.ext he)))
  · fin_cases x
    · exact ⟨⟨(0 : Fin 3), rfl⟩⟩
    · exact ⟨⟨(1 : Fin 3), rfl⟩⟩

private theorem zero : bipartiteContractionDec (bitEncode (triangle 0)) = false := by
  simp only [bipartiteContractionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, m, f, hc, hk, ⟨col⟩⟩
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨v, hv⟩ := (hc x).nonempty.some
    exact ⟨v, hv⟩
  have hf : Function.Injective f := by
    refine ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hs, le_antisymm ?_
      (Fintype.card_le_of_surjective f hs)⟩).1
    rw [Fintype.card_fin, Fintype.card_fin]
    exact hk
  have hi : Function.Injective (fun v : Fin 3 => col (f v)) := by
    intro u v he
    by_contra h
    exact col.valid (SimpleGraph.map_adj_apply' (adj 0 h) (hf.ne h)) he
  have := Fintype.card_le_of_injective _ hi
  simp at this

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    ∀ s ∈ [bitEncode (triangle 1), bitEncode (triangle 0), [true]],
      (∃ w : List Bool, w.length ≤ p.eval s.length ∧ V (s, w) = true) ↔
        s = bitEncode (triangle 1) := by
  obtain ⟨p, V, hv, h⟩ := bipartiteContraction_mem_NP
  refine ⟨p, V, hv, fun s hs => ?_⟩
  rw [← h]
  constructor
  · intro hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · rfl
    · simp [zero] at hy
    · have hd : bitDecode (α := BipartiteContractionInstance) [true] = none := rfl
      simp [bipartiteContractionDec, hd] at hy
  · rintro rfl
    exact one

end CSLibExtTest.Complexity.NPComplete.BipartiteContractionMemNP
