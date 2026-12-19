/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTreeMemNP

/-!
# Tests for MAXIMUM MINIMUM METRIC K-SPANNING TREE membership

One verifier accepts a two-point metric at its exact tree bound and rejects the empty input
and a zero-distance pair, even though the latter has target zero.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumMinimumMetricKSpanningTreeMemNP

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTree

private abbrev pair : MaximumMinimumMetricKSpanningTreeInstance := (2, [[0, 7], [7, 0]], 2, 7)

private theorem at_bound : maximumMinimumMetricKSpanningTreeDec (bitEncode pair) = true := by
  classical
  simp only [maximumMinimumMetricKSpanningTreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed dist; decide, Finset.univ, by simp [pair], fun T h => ?_⟩
  have card : T.edgeFinset.card = 1 := by
    have hc := h.card_edgeFinset
    simp [pair] at hc
    omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp card
  have hm : e ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp (he.symm ▸ Finset.mem_singleton_self e)
  rw [he, Finset.sum_singleton]
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : T.Adj a b := hm
    have hne : a.val ≠ b.val := fun hab => hadj.ne (Subtype.ext hab)
    have length : ∀ u v : Fin 2, u ≠ v → dist pair u v = 7 := by unfold dist; decide
    simp [edgeLength, length _ _ hne, length _ _ hne.symm, pair]

private abbrev bad : MaximumMinimumMetricKSpanningTreeInstance := (2, [[0, 0], [0, 0]], 2, 0)

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool), IsPolyTime v ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode pair).length ∧ v (bitEncode pair, w) = true) ∧
    ∀ x ∈ [[], bitEncode bad], ¬ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ v (x, w) = true := by
  obtain ⟨p, v, hv, spec⟩ := maximumMinimumMetricKSpanningTree_mem_NP
  refine ⟨p, v, hv, (spec _).mp at_bound, fun x hx => ?_⟩
  rw [← spec]
  have hbad : ¬ WellFormed bad := by unfold WellFormed dist; decide
  have hnil : bitDecode (α := MaximumMinimumMetricKSpanningTreeInstance) [] = none := rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [maximumMinimumMetricKSpanningTreeDec, hnil, hbad]

end CSLibExtTest.Complexity.NPComplete.MaximumMinimumMetricKSpanningTreeMemNP
