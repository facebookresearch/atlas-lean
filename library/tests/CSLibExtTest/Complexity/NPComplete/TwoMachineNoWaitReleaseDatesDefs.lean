/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineNoWaitReleaseDatesDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineNoWaitReleaseDates

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TwoMachineNoWaitReleaseDatesInstance) :
    twoMachineNoWaitReleaseDatesDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoMachineNoWaitReleaseDatesFeasible i := by
  simp [twoMachineNoWaitReleaseDatesDec, bitDecode_bitEncode]

/-- One job released at `0` runs on processor `0` at `0` and on processor `1` at `1`, ending by
`2`: accepted. -/
example : twoMachineNoWaitReleaseDatesDec
    (bitEncode (((2, [[1, 1]], 2), [0]) : TwoMachineNoWaitReleaseDatesInstance)) = true := by
  have hw : WellFormed (((2, [[1, 1]], 2), [0]) : TwoMachineNoWaitReleaseDatesInstance) :=
      by unfold WellFormed; decide
  have hf : TwoMachineNoWaitReleaseDatesFeasible ((2, [[1, 1]], 2), [0]) :=
    ⟨fun p _ => p.1, by decide, by decide, by decide, by decide⟩
  simp [twoMachineNoWaitReleaseDatesDec, bitDecode_bitEncode, hw, hf]

/-- Released at `1`, the job reaches processor `1` at `2` and ends after the bound `2`: the
well-formed instance is rejected. -/
example : WellFormed (((2, [[1, 1]], 2), [1]) : TwoMachineNoWaitReleaseDatesInstance) ∧
    twoMachineNoWaitReleaseDatesDec
        (bitEncode (((2, [[1, 1]], 2), [1]) : TwoMachineNoWaitReleaseDatesInstance)) = false := by
  have hf : ¬ TwoMachineNoWaitReleaseDatesFeasible ((2, [[1, 1]], 2), [1]) := by
    rintro ⟨σ, hend, -, hord, hrel⟩
    have e := hend ⟨1, by decide⟩ ⟨0, by decide⟩
    have r := hrel ⟨0, by decide⟩ rfl ⟨0, by decide⟩
    have h := hord ⟨0, by decide⟩ (by decide) ⟨0, by decide⟩
    change σ ⟨1, _⟩ ⟨0, _⟩ = σ ⟨0, _⟩ ⟨0, _⟩ + 1 at h
    change σ ⟨1, _⟩ ⟨0, _⟩ + 1 ≤ 2 at e
    change 1 ≤ σ ⟨0, _⟩ ⟨0, _⟩ at r
    omega
  exact ⟨by unfold WellFormed; decide, by simp [twoMachineNoWaitReleaseDatesDec,
      bitDecode_bitEncode, hf]⟩

/-- The no-wait condition is an equation: the schedule that starts the second task at `2`, one
unit after the first one ends, breaks it. -/
example : ¬ ∀ (p : Fin 2) (hp : p.1 + 1 < 2) (j : Fin 1),
    ![![0], ![2]] ⟨p.1 + 1, hp⟩ j = ![![0], ![2]] p j +
      FlowShopScheduling.len ((2, [[1, 1]], 3) : FlowShopScheduling.FlowShopSchedulingInstance)
        p j := by
  decide

/-- A missing release date reads as `0`, so the job without one is feasible; it is malformed. -/
example : TwoMachineNoWaitReleaseDatesFeasible ((2, [[1, 1]], 2), []) ∧
    ¬ WellFormed (((2, [[1, 1]], 2), []) : TwoMachineNoWaitReleaseDatesInstance) :=
  ⟨⟨fun p _ => p.1, by decide, by decide, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- Three processors are malformed, although the three-task job meets the bound `3`. -/
example : TwoMachineNoWaitReleaseDatesFeasible ((3, [[1, 1, 1]], 3), [0]) ∧
    ¬ WellFormed (((3, [[1, 1, 1]], 3), [0]) : TwoMachineNoWaitReleaseDatesInstance) :=
  ⟨⟨fun p _ => p.1, by decide, by decide, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- A job with one task is malformed. -/
example : ¬ WellFormed (((2, [[1]], 2), [0]) : TwoMachineNoWaitReleaseDatesInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoMachineNoWaitReleaseDatesDec [true] = false := by
  have h : bitDecode (α := TwoMachineNoWaitReleaseDatesInstance) [true] = none := rfl
  simp [twoMachineNoWaitReleaseDatesDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineNoWaitReleaseDates
