/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumSubgraphMatchingMemNP

/-!
# MAXIMUM SUBGRAPH MATCHING NP membership tests

The tests decide two arcless instances, one asking for all pairs of vertices and one asking for
more, an instance whose only arc is matched with itself, and an instance with a repeated arc, which
is malformed, and they extract the verifier that NP membership provides, as the NP membership
tests of CONJUNCTIVE BOOLEAN QUERY do.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumSubgraphMatchingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaximumSubgraphMatching

-- Two arcless graphs on two and three vertices, asking for all six pairs.
private def product : MaximumSubgraphMatchingInstance := (2, [], 3, [], 6)

private theorem product_accepted : maximumSubgraphMatchingDec (bitEncode product) = true := by
  classical
  simp only [maximumSubgraphMatchingDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold product WellFormed; decide, Finset.univ, by decide, ?_⟩
  intro p _ q _
  simp [product, GraphG, GraphH, digraphOfArcs]

-- The same graphs, asking for seven pairs.
private def tooMany : MaximumSubgraphMatchingInstance := (2, [], 3, [], 7)

private theorem tooMany_rejected : maximumSubgraphMatchingDec (bitEncode tooMany) = false := by
  classical
  simp only [maximumSubgraphMatchingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, R, hR, -⟩
  have h6 : R.card ≤ 6 := (Finset.card_le_univ R).trans (by decide)
  exact absurd (hR.trans h6) (by decide)

-- The arc `0 → 1` on three vertices in both graphs: matching every vertex with itself gives three
-- pairs.
example : maximumSubgraphMatchingDec
    (bitEncode ((3, [(0, 1)], 3, [(0, 1)], 3) : MaximumSubgraphMatchingInstance)) = true := by
  classical
  simp only [maximumSubgraphMatchingDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, {(0, 0), (1, 1), (2, 2)}, by decide, ?_⟩
  unfold GraphG GraphH digraphOfArcs
  decide

-- A repeated arc of `H` makes the instance malformed.
example : maximumSubgraphMatchingDec
    (bitEncode ((2, [], 2, [(1, 0), (1, 0)], 1) : MaximumSubgraphMatchingInstance)) = false := by
  classical
  simp [maximumSubgraphMatchingDec, WellFormed]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode product).length ∧
      R (bitEncode product, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode tooMany).length →
      R (bitEncode tooMany, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := maximumSubgraphMatching_mem_NP
  refine ⟨p, R, hR, (h _).mp product_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode tooMany, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [tooMany_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MaximumSubgraphMatchingMemNP
