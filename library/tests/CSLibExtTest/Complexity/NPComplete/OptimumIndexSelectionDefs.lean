/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OptimumIndexSelectionDefs

namespace MetaMathlibExt.Complexity.NPComplete.OptimumIndexSelection

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : OptimumIndexSelectionInstance) :
    optimumIndexSelectionDec (bitEncode i) = true ↔ WellFormed i ∧ OptimumIndexSelectionFeasible i := by
  simp [optimumIndexSelectionDec, bitDecode_bitEncode]

/-- Records `(0, 0)` and `(0, 1)` with bound `1`. -/
private abbrev two : OptimumIndexSelectionInstance := (2, [[0, 0], [0, 1]], 1)

/-- The same two records with bound `0`. -/
private abbrev zero : OptimumIndexSelectionInstance := (2, [[0, 0], [0, 1]], 0)

/-- Attribute `1` tells the two records apart. -/
private theorem two_feasible : OptimumIndexSelectionFeasible two := by
  refine ⟨{⟨1, by decide⟩}, fun r s hrs => ⟨⟨1, by decide⟩, by simp, ?_⟩, by simp⟩
  obtain ⟨r, hr⟩ := r
  obtain ⟨s, hs⟩ := s
  change r < 2 at hr
  change s < 2 at hs
  have : r ≠ s := fun h => hrs (Fin.ext h)
  rcases r with _ | _ | r <;> rcases s with _ | _ | s <;> first | omega | (simp [value])

/-- With no attribute two different records cannot be told apart. -/
private theorem zero_not_feasible : ¬ OptimumIndexSelectionFeasible zero := by
  rintro ⟨I, hI, hcard⟩
  have hI0 : I = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
  obtain ⟨a, ha, -⟩ := hI ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  simp [hI0] at ha

/-- The decision problem accepts two records told apart by one attribute. -/
example : optimumIndexSelectionDec (bitEncode two) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, two_feasible⟩

/-- It rejects the two records with bound `0`, a well-formed instance. -/
example : WellFormed zero ∧ optimumIndexSelectionDec (bitEncode zero) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [optimumIndexSelectionDec, bitDecode_bitEncode, zero_not_feasible]⟩

/-- It rejects a short record: `value` reads the missing component as `0`, so attribute `1`
still separates `[0]` from `(0, 1)`, and only the record length check rejects it. -/
example : OptimumIndexSelectionFeasible ((2, [[0], [0, 1]], 1) : OptimumIndexSelectionInstance) ∧
    optimumIndexSelectionDec
      (bitEncode ((2, [[0], [0, 1]], 1) : OptimumIndexSelectionInstance)) = false := by
  have hw : ¬ WellFormed ((2, [[0], [0, 1]], 1) : OptimumIndexSelectionInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨{⟨1, by decide⟩}, fun r s hrs => ⟨⟨1, by decide⟩, by simp, ?_⟩, by simp⟩, by
    simp [optimumIndexSelectionDec, bitDecode_bitEncode, hw]⟩
  obtain ⟨r, hr⟩ := r
  obtain ⟨s, hs⟩ := s
  change r < 2 at hr
  change s < 2 at hs
  have : r ≠ s := fun h => hrs (Fin.ext h)
  rcases r with _ | _ | r <;> rcases s with _ | _ | s <;> first | omega | (simp [value])

/-- Malformed: a record listed twice. -/
example : ¬ WellFormed ((1, [[0], [0]], 1) : OptimumIndexSelectionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : optimumIndexSelectionDec [true] = false := by
  have h : bitDecode (α := OptimumIndexSelectionInstance) [true] = none := rfl
  simp [optimumIndexSelectionDec, h]

end MetaMathlibExt.Complexity.NPComplete.OptimumIndexSelection
