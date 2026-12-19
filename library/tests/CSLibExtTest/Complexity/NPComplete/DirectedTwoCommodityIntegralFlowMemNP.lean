/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowMemNP

/-!
# Sparse two-commodity flow certificates

Two commodities share both arcs of a path. The vertex count need not be comparable to
its length. Test conservation, joint capacity, and rejection of an isolated sink.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlow

open MetaMathlibExt.BitstringEncoding

private def pathInstance : DirectedTwoCommodityIntegralFlowInstance :=
  (1000000, [(3, 5, 7), (5, 8, 7)], (3, 8, 2), (3, 8, 5))

private def splitFlow : Cert := [((3, 5), 2, 5), ((5, 8), 2, 5)]

private theorem path_check : check pathInstance splitFlow := by
  simp [check, pathInstance, splitFlow, WellFormed, arcs, List.forall₂_iff_zip, link, key,
    passes, balanced, incoming, outgoing, total]
  omega

-- Each arc is within capacity, but the first commodity loses one unit at vertex 5.
example : ¬ check pathInstance [((3, 5), 2, 5), ((5, 8), 1, 5)] := by
  intro h
  have he := (h.2.2.1.1 _ List.mem_cons_self).2
  simp [balanced, pathInstance, incoming, outgoing, total] at he

-- Neither flow alone exceeds capacity, but together they do.
example : ¬ link (3, 5, 7) ((3, 5), 3, 5) := by unfold link; decide

example : ¬ passes splitFlow (fun e => e.2.1) (3, 9, 1) := by
  intro h
  have := h.2
  simp [incoming, outgoing, total, splitFlow] at this

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    ∃ w : List Bool, w.length ≤ p.eval (bitEncode pathInstance).length ∧
      R (bitEncode pathInstance, w) = true := by
  obtain ⟨p, R, hR, h⟩ := directedTwoCommodityIntegralFlow_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_⟩
  simp only [directedTwoCommodityIntegralFlowDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact sound path_check

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlow
