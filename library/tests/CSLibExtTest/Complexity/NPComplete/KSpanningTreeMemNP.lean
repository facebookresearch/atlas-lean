/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KSpanningTreeMemNP

/-!
# K-SPANNING TREE NP membership tests

The tests decide a one-vertex instance (accepted, by the tree with one vertex), instances whose
edge lists repeat an edge, list an edge in both orientations or hold a loop, and instances with
`k = 0`, `k > n` or `K = 0` (all malformed, so rejected), and an undecodable bit string, and they
extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.KSpanningTreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.KSpanningTree
open MetaMathlibExt.Complexity.NPComplete.BoundedDiameterSpanningTree
  (BoundedDiameterSpanningTreeInstance endpoints Graph)

-- One vertex and no edge, `k = 1`, `K = 1`: the tree with the one vertex has weight `0`.
private def single : BoundedDiameterSpanningTreeInstance := (1, [], 1, 1)

private theorem single_accepted : kSpanningTreeDec (bitEncode single) = true := by
  classical
  simp only [kSpanningTreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed endpoints single; decide,
    (Graph single).singletonSubgraph ⟨0, by simp [single]⟩,
    SimpleGraph.IsTree.coe_singletonSubgraph _ _, ?_, ?_⟩
  · simp [single]
  · rw [SimpleGraph.edgeSet_singletonSubgraph, finsum_mem_empty]
    exact Nat.zero_le _

-- The edge `{0, 1}` listed twice is malformed.
private def repeated : BoundedDiameterSpanningTreeInstance := (2, [(0, 1, 1), (0, 1, 2)], 1, 5)

private theorem repeated_rejected : kSpanningTreeDec (bitEncode repeated) = false := by
  classical
  simp only [kSpanningTreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1 (by unfold WellFormed endpoints repeated; decide)

-- The edge `{0, 1}` listed in both orientations is malformed.
example : kSpanningTreeDec
    (bitEncode ((2, [(0, 1, 1), (1, 0, 1)], 1, 5) : BoundedDiameterSpanningTreeInstance)) =
      false := by
  classical
  simp only [kSpanningTreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1 (by unfold WellFormed endpoints; decide)

-- A loop is malformed.
example : kSpanningTreeDec
    (bitEncode ((1, [(0, 0, 1)], 1, 5) : BoundedDiameterSpanningTreeInstance)) = false := by
  classical
  simp only [kSpanningTreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1 (by unfold WellFormed endpoints; decide)

-- `k = 0`, `k > n` and `K = 0` are malformed.
example : kSpanningTreeDec
    (bitEncode ((2, [(0, 1, 1)], 0, 5) : BoundedDiameterSpanningTreeInstance)) = false := by
  classical
  simp only [kSpanningTreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1 (by unfold WellFormed endpoints; decide)

example : kSpanningTreeDec
    (bitEncode ((2, [(0, 1, 1)], 3, 5) : BoundedDiameterSpanningTreeInstance)) = false := by
  classical
  simp only [kSpanningTreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1 (by unfold WellFormed endpoints; decide)

example : kSpanningTreeDec
    (bitEncode ((2, [(0, 1, 1)], 1, 0) : BoundedDiameterSpanningTreeInstance)) = false := by
  classical
  simp only [kSpanningTreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1 (by unfold WellFormed endpoints; decide)

-- The same check as the undecodable-input test of
-- `CSLibExtTest.Complexity.NPComplete.KSpanningTreeDefs` (`rejects_undecodable` on `[true]`), with
-- that test's proof inlined.
example : kSpanningTreeDec [true] = false := by
  have hd : bitDecode (α := BoundedDiameterSpanningTreeInstance) [true] = none := rfl
  simp [kSpanningTreeDec, hd]

-- The verifier that NP membership provides accepts the one-vertex instance with a short
-- certificate and rejects the instance with a repeated edge whatever the certificate.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode single).length ∧
      R (bitEncode single, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode repeated).length →
      R (bitEncode repeated, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := kSpanningTree_mem_NP
  refine ⟨p, R, hR, (h _).mp single_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode repeated, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [repeated_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.KSpanningTreeMemNP
