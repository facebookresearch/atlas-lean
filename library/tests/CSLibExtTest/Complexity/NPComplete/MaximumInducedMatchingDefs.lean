/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumInducedMatchingDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatching

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MaximumInducedMatchingInstance) :
    maximumInducedMatchingDec (bitEncode i) = true ↔ WellFormed i ∧ MaximumInducedMatchingFeasible i := by
  simp [maximumInducedMatchingDec, bitDecode_bitEncode]

/-- The edge `0 - 1`, asking for one edge. -/
private abbrev one : MaximumInducedMatchingInstance :=
  (2, [(0, 1)], 1)

/-- The path `0 - 1 - 2 - 3`, asking for two edges. -/
private abbrev path4 : MaximumInducedMatchingInstance :=
  (4, [(0, 1), (1, 2), (2, 3)], 2)

/-- The edge is an induced matching with one edge. -/
private theorem one_feasible : MaximumInducedMatchingFeasible one :=
  ⟨[(0, 1)], List.Sublist.refl _, le_rfl, by simp, by simp⟩

/-- The path `0 - 1 - 2 - 3` has no induced matching with two edges: two adjacent edges share a
vertex, and the end edges are joined by `1 - 2`. -/
private theorem path4_not_feasible :
    ¬ MaximumInducedMatchingFeasible path4 := by
  rintro ⟨M, hM, hlen, hdis, hind⟩
  have key : ∀ M ∈ [(0, 1), (1, 2), (2, 3)].sublists, 2 ≤ M.length →
      ¬ ((∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 →
          e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) ∧
        ∀ e ∈ [(0, 1), (1, 2), (2, 3)], ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 →
          ¬ ((e.1 = e1.1 ∨ e.1 = e1.2) ∧ (e.2 = e2.1 ∨ e.2 = e2.2) ∨
            (e.2 = e1.1 ∨ e.2 = e1.2) ∧ (e.1 = e2.1 ∨ e.1 = e2.2))) := by
    decide
  exact key M (List.mem_sublists.2 hM) hlen ⟨hdis, hind⟩

/-- The decision problem accepts the edge `0 - 1`. -/
example : maximumInducedMatchingDec (bitEncode one) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, one_feasible⟩

/-- It rejects the path `0 - 1 - 2 - 3` asking for two edges, a well-formed instance. -/
example : WellFormed path4 ∧ maximumInducedMatchingDec (bitEncode path4) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [maximumInducedMatchingDec, bitDecode_bitEncode, path4_not_feasible]⟩

/-- It rejects a malformed feasible instance: the loop `(0, 0)` alone is a sublist meeting the
matching conditions, and only the no-loop requirement rejects it. -/
example : MaximumInducedMatchingFeasible ((1, [(0, 0)], 1) : MaximumInducedMatchingInstance) ∧
    maximumInducedMatchingDec (bitEncode ((1, [(0, 0)], 1) : MaximumInducedMatchingInstance)) =
      false := by
  have hw : ¬ WellFormed ((1, [(0, 0)], 1) : MaximumInducedMatchingInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨[(0, 0)], List.Sublist.refl _, le_rfl, by simp, by simp⟩, by
    simp [maximumInducedMatchingDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: an edge listed in both directions. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : MaximumInducedMatchingInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumInducedMatchingDec [true] = false := by
  have h : bitDecode (α := MaximumInducedMatchingInstance) [true] = none := rfl
  simp [maximumInducedMatchingDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatching
