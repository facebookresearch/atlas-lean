/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphMotifMemNP

/-!
# GRAPH MOTIF membership tests
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphMotif

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphMotif

/-- A verifier accepts a bounded witness for a motif in reverse vertex order. It cannot accept
one for two copies of the only vertex's color, or for an empty motif or a truncated input. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval
      (bitEncode ((2, [(1, 0)], [4, 7], [7, 4]) : GraphMotifInstance)).length ∧
      R (bitEncode ((2, [(1, 0)], [4, 7], [7, 4]) : GraphMotifInstance), w) = true) ∧
    ∀ x ∈ [bitEncode ((1, [], [4], [4, 4]) : GraphMotifInstance),
        bitEncode ((1, [], [4], []) : GraphMotifInstance), [true]],
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, h⟩ := graphMotif_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_, fun x hx w hw => ?_⟩
  · simp only [graphMotifDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨by unfold WellFormed; decide, Finset.univ, ?_, by decide⟩
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, ⟨⟨0, by simp⟩⟩⟩
    by_cases huv : u = v
    · rw [huv]
    apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.induce_adj]
    have hne := mt Subtype.ext huv
    revert hne
    generalize u.val = a, v.val = b
    fin_cases a <;> fin_cases b <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  · rw [Bool.eq_false_iff]
    intro hr
    have ha := (h x).mpr ⟨w, hw, hr⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · simp only [graphMotifDec, bitDecode_bitEncode, decide_eq_true_eq] at ha
      obtain ⟨-, S, -, he⟩ := ha
      have hc := congrArg Multiset.card he
      have hle := Finset.card_le_univ S
      simp at hc hle
      omega
    · simp only [graphMotifDec, bitDecode_bitEncode, decide_eq_true_eq] at ha
      obtain ⟨-, S, hconn, he⟩ := ha
      obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
      have hc : S.card = 0 := by simpa using congrArg Multiset.card he
      exact (Finset.card_pos.mpr (show S.Nonempty from ⟨v, hv⟩)).ne' hc
    · have ht : bitDecode (α := GraphMotifInstance) [true] = none := rfl
      simp [graphMotifDec, ht] at ha

end CSLibExtTest.Complexity.NPComplete.GraphMotif
