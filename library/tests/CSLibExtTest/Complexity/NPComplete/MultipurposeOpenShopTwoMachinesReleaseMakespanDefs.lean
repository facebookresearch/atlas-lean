/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespan

open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultipurposeFlowShopThreeJobs (Job Stage processingTime)
open MultipurposeOpenShopMakespan (MultipurposeOpenShopMakespanInstance)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeOpenShopTwoMachinesReleaseMakespanInstance) :
    multipurposeOpenShopTwoMachinesReleaseMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeOpenShopTwoMachinesReleaseMakespanFeasible i := by
  simp [multipurposeOpenShopTwoMachinesReleaseMakespanDec, bitDecode_bitEncode]

/-- Two unit intervals with no common point start at different times. -/
private theorem unit_ne {x y : ℕ} (h : Disjoint (Finset.Ico x (x + 1)) (Finset.Ico y (y + 1))) :
    x ≠ y := fun e =>
  Finset.disjoint_left.mp h (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

/-- Two machines, stages using machine `0` and machine `1`, one job of two unit operations,
the bound `2`, and the release dates `rs`. -/
private abbrev oneJob (rs : List ℕ) : MultipurposeOpenShopTwoMachinesReleaseMakespanInstance :=
  ((2, [[0], [1]], [[1, 1]], 2), rs)

/-- Every processing time of `oneJob rs` is `1`. -/
private theorem oneJob_p : processingTime (2, [[0], [1]], [[1, 1]], 2) = fun _ _ => 1 := by
  funext j s; revert j s; decide

/-- `oneJob [r]` is well formed. -/
private theorem oneJob_wellFormed (r : ℕ) : WellFormed (oneJob [r]) := by
  refine ⟨?_, rfl, rfl⟩
  dsimp only [oneJob, MultipurposeOpenShopMakespan.WellFormed,
    MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed]
  decide

/-- Released at `0`, the operations run at `0` and `1` on their machines: makespan `2`. -/
private theorem zero_feasible : MultipurposeOpenShopTwoMachinesReleaseMakespanFeasible
    (oneJob [0]) := by
  refine ⟨fun _ s => s, fun _ s => s, ?_, by decide, ?_⟩ <;> rw [oneJob_p]
  · unfold IsMPMOpenShopSchedule; decide
  · unfold completionTime; decide

/-- Released at `1`, the two operations start at `1` or later at different times, so the job
completes at `3` or later. -/
private theorem one_infeasible :
    ¬ MultipurposeOpenShopTwoMachinesReleaseMakespanFeasible (oneJob [1]) := by
  rintro ⟨σ, a, ⟨-, hd, -⟩, hr, hK⟩
  rw [oneJob_p] at hd hK
  have c0 : σ 0 0 + 1 ≤ completionTime (fun _ _ => 1) σ 0 :=
    Finset.le_sup (f := fun s => σ 0 s + 1) (Finset.mem_univ 0)
  have c1 : σ 0 1 + 1 ≤ completionTime (fun _ _ => 1) σ 0 :=
    Finset.le_sup (f := fun s => σ 0 s + 1) (Finset.mem_univ 1)
  have r0 : 1 ≤ σ 0 0 := hr 0 0
  have r1 : 1 ≤ σ 0 1 := hr 0 1
  have k : completionTime (fun _ _ => 1) σ 0 ≤ 2 := hK 0
  have := unit_ne (hd 0 0 1 (by decide))
  omega

/-- The decision problem accepts the encoding of `oneJob [0]`. -/
example :
    multipurposeOpenShopTwoMachinesReleaseMakespanDec (bitEncode (oneJob [0])) = true := by
  simp [multipurposeOpenShopTwoMachinesReleaseMakespanDec, bitDecode_bitEncode,
    oneJob_wellFormed, zero_feasible]

/-- It rejects the encoding of the well-formed instance `oneJob [1]`. -/
example : WellFormed (oneJob [1]) ∧
    multipurposeOpenShopTwoMachinesReleaseMakespanDec (bitEncode (oneJob [1])) = false :=
  ⟨oneJob_wellFormed 1, by
    simp [multipurposeOpenShopTwoMachinesReleaseMakespanDec, bitDecode_bitEncode,
      one_infeasible]⟩

/-- Malformed: no release dates. A missing release date reads as `0` (`getD`), so the
feasibility predicate alone accepts the instance. -/
example : MultipurposeOpenShopTwoMachinesReleaseMakespanFeasible (oneJob []) ∧
    ¬ WellFormed (oneJob []) ∧
    multipurposeOpenShopTwoMachinesReleaseMakespanDec (bitEncode (oneJob [])) = false := by
  have hw : ¬ WellFormed (oneJob []) := fun h => absurd h.2.2 (by decide)
  refine ⟨⟨fun _ s => s, fun _ s => s, ?_, by decide, ?_⟩, hw, ?_⟩
  · rw [oneJob_p]; unfold IsMPMOpenShopSchedule; decide
  · rw [oneJob_p]; unfold completionTime; decide
  · simp [multipurposeOpenShopTwoMachinesReleaseMakespanDec, bitDecode_bitEncode, hw]

/-- Malformed: three machines. -/
example : ¬ WellFormed (((3, [[0], [1]], [[1, 1]], 2), [0]) :
    MultipurposeOpenShopTwoMachinesReleaseMakespanInstance) := fun h => absurd h.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeOpenShopTwoMachinesReleaseMakespanDec [true] = false := by
  have h : bitDecode (α := MultipurposeOpenShopTwoMachinesReleaseMakespanInstance) [true] =
      none := rfl
  simp [multipurposeOpenShopTwoMachinesReleaseMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespan
