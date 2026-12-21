/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DirectedOptimalLinearArrangementDefs

namespace MetaMathlibExt.Complexity.NPComplete.DirectedOptimalLinearArrangement

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : DirectedOptimalLinearArrangementInstance) :
    directedOptimalLinearArrangementDec (bitEncode i) = true ↔
      WellFormed i ∧ DirectedOptimalLinearArrangementFeasible i := by
  simp [directedOptimalLinearArrangementDec, bitDecode_bitEncode]

/-- The order `0, 1` stretches the arc `0 → 1` by `1`. -/
private theorem arc_feasible :
    DirectedOptimalLinearArrangementFeasible ((2, [(0, 1)], 1) :
      DirectedOptimalLinearArrangementInstance) :=
  ⟨[0, 1], by decide, by decide, by decide⟩

/-- The decision problem accepts the arc `0 → 1` with bound `1`. -/
example : directedOptimalLinearArrangementDec
    (bitEncode ((2, [(0, 1)], 1) : DirectedOptimalLinearArrangementInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 1) : DirectedOptimalLinearArrangementInstance) := by
    unfold WellFormed; decide
  simp [directedOptimalLinearArrangementDec, bitDecode_bitEncode, hw, arc_feasible]

/-- The arcs must point forward, so a directed cycle has no arrangement at any cost. -/
private theorem cycle_infeasible :
    ¬ DirectedOptimalLinearArrangementFeasible ((2, [(0, 1), (1, 0)], 5) :
      DirectedOptimalLinearArrangementInstance) := by
  rintro ⟨perm, -, hfwd, -⟩
  have h1 := hfwd (0, 1) (by simp)
  have h2 := hfwd (1, 0) (by simp)
  simp only at h1 h2
  omega

/-- The decision problem rejects the well-formed two-cycle. -/
example : WellFormed ((2, [(0, 1), (1, 0)], 5) : DirectedOptimalLinearArrangementInstance) ∧
    directedOptimalLinearArrangementDec
      (bitEncode ((2, [(0, 1), (1, 0)], 5) :
        DirectedOptimalLinearArrangementInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [directedOptimalLinearArrangementDec, bitDecode_bitEncode, cycle_infeasible]

/-- `idxOf` places a vertex missing from the order at the end, so an arc to `5` points forward. -/
private theorem out_of_range_feasible :
    DirectedOptimalLinearArrangementFeasible ((2, [(0, 5)], 5) :
      DirectedOptimalLinearArrangementInstance) :=
  ⟨[0, 1], by decide, by decide, by decide⟩

/-- Well-formedness keeps arcs in range, so the decision problem rejects the arc to `5`. -/
example : ¬ WellFormed ((2, [(0, 5)], 5) : DirectedOptimalLinearArrangementInstance) ∧
    directedOptimalLinearArrangementDec
      (bitEncode ((2, [(0, 5)], 5) : DirectedOptimalLinearArrangementInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 5)], 5) : DirectedOptimalLinearArrangementInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [directedOptimalLinearArrangementDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the bound `0`, a repeated arc, and a loop. -/
example : ¬ WellFormed ((2, [], 0) : DirectedOptimalLinearArrangementInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (0, 1)], 2) : DirectedOptimalLinearArrangementInstance) ∧
    ¬ WellFormed ((2, [(1, 1)], 2) : DirectedOptimalLinearArrangementInstance) := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : directedOptimalLinearArrangementDec [true] = false := by
  have h : bitDecode (α := DirectedOptimalLinearArrangementInstance) [true] = none := rfl
  simp [directedOptimalLinearArrangementDec, h]

end MetaMathlibExt.Complexity.NPComplete.DirectedOptimalLinearArrangement
