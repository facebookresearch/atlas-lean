/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GateMatrixLayoutDefs

namespace MetaMathlibExt.Complexity.NPComplete.GateMatrixLayout

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : GateMatrixLayoutInstance) :
    gateMatrixLayoutDec (bitEncode i) = true ↔ WellFormed i ∧ GateMatrixLayoutFeasible i := by
  simp [gateMatrixLayoutDec, bitDecode_bitEncode]

/-- `Covers` is decidable: the row `10` covers position `0` but not position `1`. -/
example : Covers ([[true, false]], 1) (Equiv.refl _) ⟨0, by decide⟩ ⟨0, by decide⟩ ∧
    ¬ Covers ([[true, false]], 1) (Equiv.refl _) ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  decide

/-- A row covers every position between its first and last `true` entries: `101` covers the
middle position. -/
example : Covers ([[true, false, true]], 1) (Equiv.refl _) ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  decide

/-- One row with one gate needs one track. -/
private theorem one_feasible :
    GateMatrixLayoutFeasible (([[true]], 1) : GateMatrixLayoutInstance) :=
  ⟨Equiv.refl _, by decide⟩

/-- The decision problem accepts one gate with one track. -/
example : gateMatrixLayoutDec (bitEncode (([[true]], 1) : GateMatrixLayoutInstance)) = true := by
  have hw : WellFormed (([[true]], 1) : GateMatrixLayoutInstance) := by unfold WellFormed; decide
  simp [gateMatrixLayoutDec, bitDecode_bitEncode, hw, one_feasible]

/-- Two rows through the single column need two tracks, whatever the order. -/
private theorem two_rows_infeasible :
    ¬ GateMatrixLayoutFeasible (([[true], [true]], 1) : GateMatrixLayoutInstance) := by
  rintro ⟨σ, h⟩
  have h0 : ∀ a : Fin (cols (([[true], [true]], 1) : GateMatrixLayoutInstance)), (a : ℕ) = 0 :=
    fun a => by have := a.2; change (a : ℕ) < 1 at this; omega
  have hσ : σ = Equiv.refl _ := Equiv.ext fun a => Fin.ext ((h0 (σ a)).trans (h0 _).symm)
  subst hσ
  exact absurd (h ⟨0, by decide⟩) (by decide)

/-- The decision problem rejects the well-formed two rows with one track. -/
example : WellFormed (([[true], [true]], 1) : GateMatrixLayoutInstance) ∧
    gateMatrixLayoutDec (bitEncode (([[true], [true]], 1) : GateMatrixLayoutInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [gateMatrixLayoutDec, bitDecode_bitEncode, two_rows_infeasible]

/-- The column count is the length of the first row; a shorter later row reads as `false`, and
the layout is feasible. -/
private theorem ragged_feasible :
    GateMatrixLayoutFeasible (([[true, false], []], 1) : GateMatrixLayoutInstance) :=
  ⟨Equiv.refl _, by decide⟩

/-- Well-formedness requires rows of equal length, so the decision problem rejects it. -/
example : ¬ WellFormed (([[true, false], []], 1) : GateMatrixLayoutInstance) ∧
    gateMatrixLayoutDec (bitEncode (([[true, false], []], 1) : GateMatrixLayoutInstance)) =
      false := by
  have hw : ¬ WellFormed (([[true, false], []], 1) : GateMatrixLayoutInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [gateMatrixLayoutDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: zero tracks. -/
example : ¬ WellFormed (([[true]], 0) : GateMatrixLayoutInstance) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : gateMatrixLayoutDec [true] = false := by
  have h : bitDecode (α := GateMatrixLayoutInstance) [true] = none := rfl
  simp [gateMatrixLayoutDec, h]

end MetaMathlibExt.Complexity.NPComplete.GateMatrixLayout
