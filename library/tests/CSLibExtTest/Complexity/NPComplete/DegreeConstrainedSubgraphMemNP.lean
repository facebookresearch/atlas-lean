/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DegreeConstrainedSubgraphMemNP

/-!
# DEGREE CONSTRAINED SUBGRAPH NP membership tests

The tests decide an edge whose two ends allow only degree `0`, which the empty subgraph meets,
and a single vertex that must have degree `1`, which no subgraph meets, and they read the bound and
the verifier of the membership theorem on these two instances.
-/

namespace CSLibExtTest.Complexity.NPComplete.DegreeConstrainedSubgraphMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSubgraph

-- The edge `0 — 1`, both of whose ends allow only degree `0`.
private abbrev edgeZero : DegreeConstrainedSubgraphInstance := ([[0], [0]], [(0, 1)])

private theorem edgeZero_accepted :
    degreeConstrainedSubgraphDec (bitEncode edgeZero) = true := by
  classical
  simp only [degreeConstrainedSubgraphDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hz : ∀ v : Fin 2, (0 : ℕ) ∈ edgeZero.1[v] := by decide
  refine ⟨by unfold WellFormed; decide, ⊥, bot_le, fun v => ?_⟩
  convert hz v using 1
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
  exact Finset.eq_empty_of_forall_notMem fun w hw => by simp at hw

-- A single vertex that must have degree `1`: its only subgraph has no edge.
private abbrev lonely : DegreeConstrainedSubgraphInstance := ([[1]], [])

private theorem lonely_rejected :
    degreeConstrainedSubgraphDec (bitEncode lonely) = false := by
  classical
  simp only [degreeConstrainedSubgraphDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, H, -, hdeg⟩
  have h0 : H.degree 0 = 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun w hw => ?_
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hw0 : w = 0 := Fin.ext (by have := w.isLt; simp at this ⊢)
    exact H.loopless.irrefl 0 (hw0 ▸ hw)
  have h := hdeg 0
  rw [h0] at h
  simp at h

/-- The membership theorem gives a bound `p` and a verifier `R` under which every certificate of
`lonely` of length at most `p` of its encoding's length is rejected, while some certificate of
`edgeZero` within the same kind of bound is accepted. -/
example : ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool,
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode lonely).length →
      R (bitEncode lonely, w) = false) ∧
    ∃ w : List Bool, w.length ≤ p.eval (bitEncode edgeZero).length ∧
      R (bitEncode edgeZero, w) = true := by
  obtain ⟨p, R, -, h⟩ := degreeConstrainedSubgraph_mem_NP
  refine ⟨p, R, fun w hw => ?_, (h _).mp edgeZero_accepted⟩
  cases hr : R (bitEncode lonely, w)
  · rfl
  · simpa [lonely_rejected] using (h _).mpr ⟨w, hw, hr⟩

end CSLibExtTest.Complexity.NPComplete.DegreeConstrainedSubgraphMemNP
