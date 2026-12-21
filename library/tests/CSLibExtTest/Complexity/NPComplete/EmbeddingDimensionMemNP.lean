/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EmbeddingDimensionMemNP
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Tests for the EMBEDDING DIMENSION verifier theorem

The two branches must both admit short certificates. An overfull host and a malformed unary
count must not, even when the dimension bound alone would allow the latter graph.
-/

namespace CSLibExtTest.Complexity.NPComplete.EmbeddingDimensionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.EmbeddingDimension
open MetaMathlibExt.Complexity.NPComplete.NesetrilRodlDimension (NesetrilRodlDimensionInstance)

private def isolated (n : ℕ) : NesetrilRodlDimensionInstance := (List.replicate n true, [], 1)

-- The two endpoints of the path in dimension one are nonadjacent.
private theorem two : embeddingDimensionDec (bitEncode (isolated 2)) = true := by
  simp only [embeddingDimensionDec, bitDecode_bitEncode, decide_eq_true_eq]
  let f : Fin 2 → Fin 1 → Fin 3 := fun u _ => if u = 0 then 0 else 2
  have hi : Function.Injective f := by
    intro u v h
    have h0 := congrFun h 0
    simp only [f] at h0
    split at h0 <;> split at h0 <;> first | contradiction | omega
  refine ⟨by simp [WellFormed, isolated], ⟨⟨⟨f, hi⟩, fun {u v} => ?_⟩⟩⟩
  change Fin 2 at u v
  change (Host 1).Adj (f u) (f v) ↔ (Cslib.Complexity.Karp.edgeGraph 2 []).Adj u v
  rw [Host, SimpleGraph.fromRel_adj, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  revert u v
  decide

private theorem four : embeddingDimensionDec (bitEncode (isolated 4)) = false := by
  simp only [embeddingDimensionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, ⟨f⟩⟩
  have h := Fintype.card_le_of_injective f f.injective
  change Fintype.card (Fin 4) ≤ Fintype.card (Fin 1 → Fin 3) at h
  simp at h

-- Empty graph, K = 2 written with the noncanonical payload [false].
private theorem empty : embeddingDimensionDec [false, false, false] = true := by
  have h : bitDecode (α := NesetrilRodlDimensionInstance) [false, false, false] =
      some ([], [], 2) := rfl
  simp only [embeddingDimensionDec, h, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], ⟨⟨⟨Fin.elim0, fun u => u.elim0⟩, fun {u} => u.elim0⟩⟩⟩

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    ∀ x ∈ [bitEncode (isolated 2), [false, false, false]],
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true := by
  obtain ⟨p, V, ht, hv⟩ := embeddingDimension_mem_NP
  refine ⟨p, V, ht, fun x hx => (hv x).mp ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact two
  · exact empty

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    ∀ x ∈ [bitEncode (isolated 4), bitEncode (([false], [], 2) : NesetrilRodlDimensionInstance),
        [true]], ∀ w : List Bool, w.length ≤ p.eval x.length → V (x, w) = false := by
  obtain ⟨p, V, ht, hv⟩ := embeddingDimension_mem_NP
  refine ⟨p, V, ht, fun x hx w hw => ?_⟩
  have h : embeddingDimensionDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact four
    · simp [embeddingDimensionDec, WellFormed]
    · rfl
  cases he : V (x, w) with
  | false => rfl
  | true => exact absurd ((hv x).mpr ⟨w, hw, he⟩) (by simp [h])

end CSLibExtTest.Complexity.NPComplete.EmbeddingDimensionMemNP
