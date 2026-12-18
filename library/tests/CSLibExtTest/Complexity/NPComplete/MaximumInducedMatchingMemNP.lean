/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumInducedMatchingMemNP

/-!
# MAXIMUM INDUCED MATCHING NP membership tests

The tests decide two disjoint edges with bound two, a path of three edges with bound two (its two
outer edges are joined by the middle one), two edges with a common endpoint with bound two, the
empty graph with bound zero, four malformed instances and an undecodable bit string, and they
extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumInducedMatchingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatching

-- The edges `{0, 1}` and `{2, 3}` form an induced matching of two edges.
private def twoEdges : MaximumInducedMatchingInstance := (4, [(0, 1), (2, 3)], 2)

private theorem twoEdges_accepted :
    maximumInducedMatchingDec (bitEncode twoEdges) = true := by
  classical
  simp only [maximumInducedMatchingDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, [(0, 1), (2, 3)], List.Sublist.refl _, le_rfl, by decide,
    by decide⟩

-- In the path `0 - 1 - 2 - 3`, the only two edges without a common endpoint are joined by the
-- middle edge, so there is no induced matching of two edges.
private def path : MaximumInducedMatchingInstance := (4, [(0, 1), (1, 2), (2, 3)], 2)

private theorem path_rejected : maximumInducedMatchingDec (bitEncode path) = false := by
  classical
  simp only [maximumInducedMatchingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, M, hsub, hK, -, hind⟩
  have key : ∀ M ∈ ([(0, 1), (1, 2), (2, 3)] : List (ℕ × ℕ)).sublists, 2 ≤ M.length →
      ¬ ∀ e ∈ ([(0, 1), (1, 2), (2, 3)] : List (ℕ × ℕ)), ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 →
        ¬ ((e.1 = e1.1 ∨ e.1 = e1.2) ∧ (e.2 = e2.1 ∨ e.2 = e2.2) ∨
          (e.2 = e1.1 ∨ e.2 = e1.2) ∧ (e.1 = e2.1 ∨ e.1 = e2.2)) := by
    decide
  exact key M (List.mem_sublists.mpr hsub) hK hind

-- Two edges with the common endpoint `0` are not an induced matching.
example : maximumInducedMatchingDec
    (bitEncode ((3, [(0, 1), (0, 2)], 2) : MaximumInducedMatchingInstance)) = false := by
  classical
  simp only [maximumInducedMatchingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, M, hsub, hK, hdisj, -⟩
  have key : ∀ M ∈ ([(0, 1), (0, 2)] : List (ℕ × ℕ)).sublists, 2 ≤ M.length →
      ¬ ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2 := by
    decide
  exact key M (List.mem_sublists.mpr hsub) hK hdisj

-- The empty graph has the empty induced matching.
example : maximumInducedMatchingDec
    (bitEncode ((0, [], 0) : MaximumInducedMatchingInstance)) = true := by
  classical
  simp only [maximumInducedMatchingDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, [], List.Sublist.slnil, le_rfl, by decide, by decide⟩

-- A repeated edge, an edge with its reverse, a loop and an endpoint outside the vertex set make an
-- instance malformed.
example : maximumInducedMatchingDec
    (bitEncode ((3, [(0, 1), (0, 1)], 1) : MaximumInducedMatchingInstance)) = false := by
  classical
  simp [maximumInducedMatchingDec, WellFormed]

example : maximumInducedMatchingDec
    (bitEncode ((3, [(0, 1), (1, 0)], 1) : MaximumInducedMatchingInstance)) = false := by
  classical
  simp [maximumInducedMatchingDec, WellFormed]

example : maximumInducedMatchingDec
    (bitEncode ((2, [(1, 1)], 0) : MaximumInducedMatchingInstance)) = false := by
  classical
  simp [maximumInducedMatchingDec, WellFormed]

example : maximumInducedMatchingDec
    (bitEncode ((2, [(0, 2)], 0) : MaximumInducedMatchingInstance)) = false := by
  classical
  simp [maximumInducedMatchingDec, WellFormed]

example : maximumInducedMatchingDec [true] = false := by
  have hd : bitDecode (α := MaximumInducedMatchingInstance) [true] = none := rfl
  simp [maximumInducedMatchingDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode twoEdges).length ∧
      R (bitEncode twoEdges, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode path).length →
      R (bitEncode path, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := maximumInducedMatching_mem_NP
  refine ⟨p, R, hR, (h _).mp twoEdges_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode path, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [path_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MaximumInducedMatchingMemNP
