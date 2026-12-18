/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardinessDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardiness

open TwoMachineSingleServerUnitWeightedTardiness (IsSingleServerSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : TwoMachineSingleServerUnitTotalTardinessInstance) :
    twoMachineSingleServerUnitTotalTardinessDec (bitEncode i) = true ↔
      TwoMachineSingleServerUnitTotalTardinessFeasible i := by
  simp [twoMachineSingleServerUnitTotalTardinessDec, bitDecode_bitEncode]

/-- Two jobs with unit setups due at `2`; bound `K`. -/
private abbrev two (K : ℕ) : TwoMachineSingleServerUnitTotalTardinessInstance :=
  ([(1, 2), (1, 2)], K)

/-- Job `0` is set up at `0` on machine `0` and done at `2`; job `1` is set up at `1` on
machine `1` and done at `3`, one unit late. -/
private theorem two_one_feasible : TwoMachineSingleServerUnitTotalTardinessFeasible (two 1) := by
  refine ⟨fun j => if (j : ℕ) = 0 then 0 else 1, fun j => j, ?_, by decide⟩
  unfold IsSingleServerSchedule
  decide

/-- Total tardiness `0` needs both setups at time `0`, but the single server does one at a
time. -/
private theorem two_zero_infeasible :
    ¬ TwoMachineSingleServerUnitTotalTardinessFeasible (two 0) := by
  rintro ⟨μ, t, ⟨hs, -⟩, hsum⟩
  change ∑ j : Fin 2, (t j + ([(1, 2), (1, 2)].get j).1 + 1 - ([(1, 2), (1, 2)].get j).2) ≤ 0
    at hsum
  rw [Fin.sum_univ_two] at hsum
  change t 0 + 1 + 1 - 2 + (t 1 + 1 + 1 - 2) ≤ 0 at hsum
  have hd := hs 0 1 (by decide)
  rw [show t 0 = 0 by omega, show t 1 = 0 by omega] at hd
  revert hd
  decide

/-- The decision problem accepts the encoding of `two 1`. -/
example : twoMachineSingleServerUnitTotalTardinessDec (bitEncode (two 1)) = true := by
  simp [twoMachineSingleServerUnitTotalTardinessDec, bitDecode_bitEncode, two_one_feasible]

/-- It rejects the encoding of `two 0`. -/
example : twoMachineSingleServerUnitTotalTardinessDec (bitEncode (two 0)) = false := by
  simp [twoMachineSingleServerUnitTotalTardinessDec, bitDecode_bitEncode, two_zero_infeasible]

/-- An early job contributes `0`, not a negative amount: setup `1`, due at `9`, done at `2`. -/
example : TwoMachineSingleServerUnitTotalTardinessFeasible ([(1, 9)], 0) :=
  ⟨fun _ => 0, fun _ => 0, by unfold IsSingleServerSchedule; decide, by decide⟩

/-- There is no well-formedness condition: the instance with no jobs and bound `0` is
accepted. -/
example : twoMachineSingleServerUnitTotalTardinessDec
    (bitEncode (([], 0) : TwoMachineSingleServerUnitTotalTardinessInstance)) = true := by
  have hf : TwoMachineSingleServerUnitTotalTardinessFeasible ([], 0) :=
    ⟨Fin.elim0, Fin.elim0, ⟨fun j => j.elim0, fun j => j.elim0⟩, by simp⟩
  simp [twoMachineSingleServerUnitTotalTardinessDec, bitDecode_bitEncode, hf]

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoMachineSingleServerUnitTotalTardinessDec [true] = false := by
  have h : bitDecode (α := TwoMachineSingleServerUnitTotalTardinessInstance) [true] = none := rfl
  simp [twoMachineSingleServerUnitTotalTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardiness
