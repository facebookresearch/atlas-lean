/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineFlowShopReleaseDatesDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopReleaseDates

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TwoMachineFlowShopReleaseDatesInstance) :
    twoMachineFlowShopReleaseDatesDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoMachineFlowShopReleaseDatesFeasible i := by
  simp [twoMachineFlowShopReleaseDatesDec, bitDecode_bitEncode]

/-- One job released at `0` runs on processor `0` at `0` and on processor `1` at `1`, ending by
`2`: accepted. -/
example : twoMachineFlowShopReleaseDatesDec
    (bitEncode (((2, [[1, 1]], 2), [0]) : TwoMachineFlowShopReleaseDatesInstance)) = true := by
  have hw : WellFormed (((2, [[1, 1]], 2), [0]) : TwoMachineFlowShopReleaseDatesInstance) :=
      by unfold WellFormed; decide
  have hf : TwoMachineFlowShopReleaseDatesFeasible ((2, [[1, 1]], 2), [0]) :=
    ⟨fun p _ => p.1, by decide, by decide, by decide, by decide⟩
  simp [twoMachineFlowShopReleaseDatesDec, bitDecode_bitEncode, hw, hf]

/-- Released at `1`, the job reaches processor `1` at `2` and ends after the bound `2`: the
well-formed instance is rejected. -/
example : WellFormed (((2, [[1, 1]], 2), [1]) : TwoMachineFlowShopReleaseDatesInstance) ∧
    twoMachineFlowShopReleaseDatesDec
        (bitEncode (((2, [[1, 1]], 2), [1]) : TwoMachineFlowShopReleaseDatesInstance)) = false := by
  have hf : ¬ TwoMachineFlowShopReleaseDatesFeasible ((2, [[1, 1]], 2), [1]) := by
    rintro ⟨σ, hend, -, hord, hrel⟩
    have e := hend ⟨1, by decide⟩ ⟨0, by decide⟩
    have r := hrel ⟨0, by decide⟩ rfl ⟨0, by decide⟩
    have h := hord ⟨0, by decide⟩ (by decide) ⟨0, by decide⟩
    change σ ⟨0, _⟩ ⟨0, _⟩ + 1 ≤ σ ⟨1, _⟩ ⟨0, _⟩ at h
    change σ ⟨1, _⟩ ⟨0, _⟩ + 1 ≤ 2 at e
    change 1 ≤ σ ⟨0, _⟩ ⟨0, _⟩ at r
    omega
  exact ⟨by unfold WellFormed; decide, by simp [twoMachineFlowShopReleaseDatesDec,
      bitDecode_bitEncode, hf]⟩

/-- The release dates keep the processors busy: two jobs released at `1` share processor `0`, so
one of them starts there at `2`, reaches processor `1` at `3` and ends after the bound `3`. -/
example : ¬ TwoMachineFlowShopReleaseDatesFeasible ((2, [[1, 1], [1, 1]], 3), [1, 1]) := by
  rintro ⟨σ, hend, hdis, hord, hrel⟩
  have e0 := hend ⟨1, by decide⟩ ⟨0, by decide⟩
  have e1 := hend ⟨1, by decide⟩ ⟨1, by decide⟩
  have o0 := hord ⟨0, by decide⟩ (by decide) ⟨0, by decide⟩
  have o1 := hord ⟨0, by decide⟩ (by decide) ⟨1, by decide⟩
  have r0 := hrel ⟨0, by decide⟩ rfl ⟨0, by decide⟩
  have r1 := hrel ⟨0, by decide⟩ rfl ⟨1, by decide⟩
  have d := hdis ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  change σ ⟨1, _⟩ ⟨0, _⟩ + 1 ≤ 3 at e0
  change σ ⟨1, _⟩ ⟨1, _⟩ + 1 ≤ 3 at e1
  change σ ⟨0, _⟩ ⟨0, _⟩ + 1 ≤ σ ⟨1, _⟩ ⟨0, _⟩ at o0
  change σ ⟨0, _⟩ ⟨1, _⟩ + 1 ≤ σ ⟨1, _⟩ ⟨1, _⟩ at o1
  change 1 ≤ σ ⟨0, _⟩ ⟨0, _⟩ at r0
  change 1 ≤ σ ⟨0, _⟩ ⟨1, _⟩ at r1
  change σ ⟨0, _⟩ ⟨0, _⟩ + 1 ≤ σ ⟨0, _⟩ ⟨1, _⟩ ∨ σ ⟨0, _⟩ ⟨1, _⟩ + 1 ≤ σ ⟨0, _⟩ ⟨0, _⟩ at d
  omega

/-- A missing release date reads as `0`, so the job without one is feasible; it is malformed. -/
example : TwoMachineFlowShopReleaseDatesFeasible ((2, [[1, 1]], 2), []) ∧
    ¬ WellFormed (((2, [[1, 1]], 2), []) : TwoMachineFlowShopReleaseDatesInstance) :=
  ⟨⟨fun p _ => p.1, by decide, by decide, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- Three processors are malformed, although the three-task job meets the bound `3`. -/
example : TwoMachineFlowShopReleaseDatesFeasible ((3, [[1, 1, 1]], 3), [0]) ∧
    ¬ WellFormed (((3, [[1, 1, 1]], 3), [0]) : TwoMachineFlowShopReleaseDatesInstance) :=
  ⟨⟨fun p _ => p.1, by decide, by decide, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- A job with one task is malformed. -/
example : ¬ WellFormed (((2, [[1]], 2), [0]) : TwoMachineFlowShopReleaseDatesInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoMachineFlowShopReleaseDatesDec [true] = false := by
  have h : bitDecode (α := TwoMachineFlowShopReleaseDatesInstance) [true] = none := rfl
  simp [twoMachineFlowShopReleaseDatesDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopReleaseDates
