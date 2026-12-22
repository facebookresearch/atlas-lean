/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import Mathlib.Tactic.FinCases

/-!
# MAXIMUM LEAF SPANNING TREE NP membership tests

The tests decide a star whose three leaves meet the bound, a graph with too few edges for a spanning
tree, a bound above the number of vertices, two malformed instances and an undecodable bit string,
and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree

-- The star with center `0` and leaves `1`, `2` and `3`, with the bound `3`.
private def star : MaximumLeafSpanningTreeInstance := (4, [(0, 1), (0, 2), (0, 3)], 3)

private theorem star_accepted : maximumLeafSpanningTreeDec (bitEncode star) = true := by
  classical
  simp only [maximumLeafSpanningTreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  change WellFormed (4, [(0, 1), (0, 2), (0, 3)], 3) ∧
    MaximumLeafSpanningTreeFeasible (4, [(0, 1), (0, 2), (0, 3)], 3)
  refine ⟨by simp [WellFormed], [(0, 1), (0, 2), (0, 3)], List.Sublist.refl _, by decide,
    rfl, ?_, ({1, 2, 3} : Finset (Fin 4)), by decide, ?_⟩
  · have h0 : ∀ v : Fin 4,
        (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (0, 2), (0, 3)]).Reachable 0 v := by
      intro v
      fin_cases v
      · rfl
      all_goals exact SimpleGraph.Adj.reachable (by simp [Cslib.Complexity.Karp.edgeGraph])
    exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩
  · intro v hv
    fin_cases v
    · simp at hv
    · exact ⟨(0, 1), ⟨by simp, by simp⟩, by rintro ⟨a, b⟩ ⟨he, hab⟩; simp at he hab ⊢; omega⟩
    · exact ⟨(0, 2), ⟨by simp, by simp⟩, by rintro ⟨a, b⟩ ⟨he, hab⟩; simp at he hab ⊢; omega⟩
    · exact ⟨(0, 3), ⟨by simp, by simp⟩, by rintro ⟨a, b⟩ ⟨he, hab⟩; simp at he hab ⊢; omega⟩

-- Three vertices and one edge: no spanning tree.
private def sparse : MaximumLeafSpanningTreeInstance := (3, [(0, 1)], 0)

private theorem sparse_rejected : maximumLeafSpanningTreeDec (bitEncode sparse) = false := by
  classical
  simp only [maximumLeafSpanningTreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  change ¬(WellFormed (3, [(0, 1)], 0) ∧ MaximumLeafSpanningTreeFeasible (3, [(0, 1)], 0))
  rintro ⟨-, T, hT, -, hlen, -⟩
  have := hT.length_le
  simp only [List.length_cons, List.length_nil] at this hlen
  omega

-- Two vertices cannot have three leaves.
example : maximumLeafSpanningTreeDec
    (bitEncode ((2, [(0, 1)], 3) : MaximumLeafSpanningTreeInstance)) = false := by
  classical
  simp only [maximumLeafSpanningTreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, T, -, -, -, -, leaves, hK, -⟩
  have := leaves.card_le_univ
  simp only [Fintype.card_fin] at this hK
  omega

-- A loop, and an instance without vertices, are malformed.
example : maximumLeafSpanningTreeDec
    (bitEncode ((2, [(1, 1)], 0) : MaximumLeafSpanningTreeInstance)) = false := by
  classical
  simp [maximumLeafSpanningTreeDec, WellFormed]

example : maximumLeafSpanningTreeDec
    (bitEncode ((0, [], 0) : MaximumLeafSpanningTreeInstance)) = false := by
  classical
  simp [maximumLeafSpanningTreeDec, WellFormed]

example : maximumLeafSpanningTreeDec [true] = false := by
  have hd : bitDecode (α := MaximumLeafSpanningTreeInstance) [true] = none := rfl
  simp [maximumLeafSpanningTreeDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode star).length ∧ R (bitEncode star, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode sparse).length →
      R (bitEncode sparse, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := maximumLeafSpanningTree_mem_NP
  refine ⟨p, R, hR, (h _).mp star_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode sparse, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [sparse_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
