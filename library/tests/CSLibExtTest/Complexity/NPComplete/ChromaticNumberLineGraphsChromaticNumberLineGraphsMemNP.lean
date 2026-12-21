/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChromaticNumberLineGraphsChromaticNumberLineGraphsMemNP

/-!
# Tests for CHROMATIC NUMBER on line graphs

The same polynomial-time verifier must handle encoded instances and invalid input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberLineGraphs

open MetaMathlibExt.BitstringEncoding
open GraphColoring (GraphColoringInstance GraphColoringFeasible)

-- The verifier characterizes the graph predicate on every canonical encoding,
-- and rejects undecodable strings for every witness within its bound.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∀ i : GraphColoringInstance, (WellFormed i ∧ GraphColoringFeasible i) ↔
      ∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ R (bitEncode i, w)) ∧
    (∀ x : List Bool, bitDecode (α := GraphColoringInstance) x = none →
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false) := by
  obtain ⟨p, R, hp, h⟩ := chromaticNumberLineGraphs_mem_NP
  refine ⟨p, R, hp, fun i => ?_, fun x hx w hw => ?_⟩
  · rw [← h]
    simp [chromaticNumberLineGraphsDec]
  · apply Bool.eq_false_iff.mpr
    intro hr
    have yes := (h x).mpr ⟨w, hw, hr⟩
    simp [chromaticNumberLineGraphsDec, hx] at yes

private def oversized : List Bool := bitEncode ((3, [(0, 1), (1, 2)], 4) : GraphColoringInstance)

-- Even a colorable graph is rejected when the color bound exceeds its vertex count.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    ∀ w : List Bool, w.length ≤ p.eval oversized.length →
      R (oversized, w) = false := by
  obtain ⟨p, R, hp, h⟩ := chromaticNumberLineGraphs_mem_NP
  refine ⟨p, R, hp, fun w hw => Bool.eq_false_iff.mpr fun hr => ?_⟩
  have yes := (h (bitEncode ((3, [(0, 1), (1, 2)], 4) : GraphColoringInstance))).mpr
    ⟨w, hw, hr⟩
  simp [chromaticNumberLineGraphsDec, WellFormed] at yes

-- Giving each vertex its own color supplies a bounded witness for every
-- well-formed line graph at the upper endpoint of the allowed color range.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    ∀ (n : ℕ) (es : List (ℕ × ℕ)), WellFormed (n, es, n) →
      ∃ w : List Bool, w.length ≤ p.eval (bitEncode (n, es, n)).length ∧
        R (bitEncode (n, es, n), w) = true := by
  obtain ⟨p, R, hp, h⟩ := chromaticNumberLineGraphs_mem_NP
  refine ⟨p, R, hp, fun n es hw => ?_⟩
  rw [← h]
  simp only [chromaticNumberLineGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨hw, ⟨SimpleGraph.Coloring.mk id (fun he => he.ne)⟩⟩

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberLineGraphs
