/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PancakeFlipping.Formula
public import CSLibExt.Complexity.NPComplete.PancakeFlippingDefs

/-!
# The reduction on bitstrings

Check all syntax conditions of monotone 3-SAT before emitting columns and
rows. An invalid input maps to a transposition with no flips allowed.
For a valid input the bound is the exact breakpoint count of the layout.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

namespace Translate

/-- The word for a formula, using one column per distinct label and one row per clause. -/
def word (φ : Cslib.Logic.LegacyPL.CNF) := program (columns (names φ)) (rows (names φ).length φ)

/-- An instance with the exact breakpoint budget for valid input. An invalid
instance maps to a fixed no-instance. -/
def build (i : MonotoneThreeSat.MonotoneThreeSatInstance) : PancakeFlippingInstance :=
  letI : Decidable (MonotoneThreeSat.WellFormed i) := by
    unfold MonotoneThreeSat.WellFormed
    infer_instance
  if MonotoneThreeSat.WellFormed i then (word i.2, budget (word i.2)) else ([2, 1], 0)

/-- Every output, including the default for a malformed instance, is well formed. -/
theorem build_wellFormed (i : MonotoneThreeSat.MonotoneThreeSatInstance) :
    WellFormed (build i) := by
  unfold build
  split
  · rename_i h
    have hp := program_perm (distinct i.2) (covers h)
      (packed (names i.2) i.2)
    unfold WellFormed
    dsimp only [word]
    rw [hp.length_eq, List.length_range']
    exact hp
  · exact List.Perm.swap _ _ _

private theorem no_default : ¬ PancakeFlippingFeasible ([2, 1], 0) := by
  rintro ⟨rs, h, _, he⟩
  obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
  contradiction

/-- Feasibility of the output is equivalent to validity and satisfiability together. -/
theorem build_iff (i : MonotoneThreeSat.MonotoneThreeSatInstance) :
    PancakeFlippingFeasible (build i) ↔
      MonotoneThreeSat.WellFormed i ∧ MonotoneThreeSat.MonotoneThreeSatFeasible i := by
  unfold build
  split
  · rename_i hw
    rw [and_iff_right hw]
    exact (program_feasible (distinct i.2) (covers hw) (packed (names i.2) i.2)).trans
      (satisfied_iff hw _)
  · rename_i h
    simp [no_default, h]

/-- Decode a source instance and encode the compiler output. On decoding
failure encode the transposition with budget zero. -/
def reduce (x : List Bool) : List Bool :=
  BitstringEncoding.bitEncode
    ((BitstringEncoding.bitDecode x).elim (([2, 1], 0) : PancakeFlippingInstance) build)

/-- The reduction preserves the answer on all bitstrings. -/
theorem reduce_correct (x : List Bool) :
    MonotoneThreeSat.monotoneThreeSatDec x = pancakeFlippingDec (reduce x) := by
  classical
  unfold MonotoneThreeSat.monotoneThreeSatDec pancakeFlippingDec reduce
  rw [BitstringEncoding.bitDecode_bitEncode]
  cases BitstringEncoding.bitDecode (α := MonotoneThreeSat.MonotoneThreeSatInstance) x with
  | none => simp [no_default]
  | some i =>
    simp only [Option.elim_some]
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      apply decide_eq_true
      exact ⟨build_wellFormed i, (build_iff i).mpr (of_decide_eq_true h)⟩
    · intro h
      exact decide_eq_true ((build_iff i).mp (of_decide_eq_true h).2)

end Translate

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
