/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesReleaseMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesReleaseMakespan

open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance Job Stage
  processingTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultiprocessorTaskOpenShopTwoMachinesReleaseMakespanInstance) :
    multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiprocessorTaskOpenShopTwoMachinesReleaseMakespanFeasible i := by
  simp [multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec, bitDecode_bitEncode]

/-- Two unit intervals with no common point start at different times. -/
private theorem unit_ne {x y : ℕ} (h : Disjoint (Finset.Ico x (x + 1)) (Finset.Ico y (y + 1))) :
    x ≠ y := fun e =>
  Finset.disjoint_left.mp h (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
/-- One job whose two operations use machines `0` and `1`, run one after the other. -/
private theorem two_stage_schedule :
    IsMPTOpenShopSchedule (n := 1) [[0], [1]] (fun _ _ => 1) (fun _ s => s) := by
  have hs : ∀ s : Fin [[0], [1]].length, s = 0 ∨ s = 1 := by decide
  have hj : ∀ x y : Fin 1, x = y := by decide
  refine ⟨by decide, fun i s i' s' hne ⟨k, h1, h2⟩ => ?_⟩
  rw [hj i i'] at hne
  rcases hs s with rfl | rfl <;> rcases hs s' with rfl | rfl
  · exact absurd rfl hne
  · simp at h1 h2; omega
  · simp at h1 h2; omega
  · exact absurd rfl hne
/-- Two machines, stages using machine `0` and machine `1`, one job of two unit operations,
the bound `2`, and the release dates `rs`. -/
private abbrev oneJob (rs : List ℕ) :
    MultiprocessorTaskOpenShopTwoMachinesReleaseMakespanInstance :=
  ((2, [[0], [1]], [[1, 1]], 2), rs)

/-- Every processing time of `oneJob rs` is `1`. -/
private theorem oneJob_p : processingTime (2, [[0], [1]], [[1, 1]], 2) = fun _ _ => 1 := by
  funext j s; revert j s; decide

/-- `oneJob [r]` is well formed. -/
private theorem oneJob_wellFormed (r : ℕ) : WellFormed (oneJob [r]) := by
  refine ⟨?_, rfl⟩
  dsimp only [oneJob, MultiprocessorTaskOpenShopTwoMachinesTotalCompletion.WellFormed,
    MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed]
  decide

/-- Released at `0`, the two operations run at `0` and `1`: makespan `2`. -/
private theorem zero_feasible : MultiprocessorTaskOpenShopTwoMachinesReleaseMakespanFeasible
    (oneJob [0]) :=
  ⟨fun _ s => s, by rw [oneJob_p]; exact two_stage_schedule, by decide, by
    rw [oneJob_p]; unfold completionTime; decide⟩

/-- Released at `1`, the two operations start at `1` or later at different times, so the job
completes at `3` or later. -/
private theorem one_infeasible :
    ¬ MultiprocessorTaskOpenShopTwoMachinesReleaseMakespanFeasible (oneJob [1]) := by
  rintro ⟨σ, ⟨hd, -⟩, hr, hK⟩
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
example : multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec (bitEncode (oneJob [0])) =
    true := by
  simp [multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec, bitDecode_bitEncode,
    oneJob_wellFormed, zero_feasible]

/-- It rejects the encoding of the well-formed instance `oneJob [1]`. -/
example : WellFormed (oneJob [1]) ∧
    multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec (bitEncode (oneJob [1])) = false :=
  ⟨oneJob_wellFormed 1, by
    simp [multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec, bitDecode_bitEncode,
      one_infeasible]⟩

/-- Malformed: no release dates. A missing release date reads as `0` (`getD`), so the
feasibility predicate alone accepts the instance. -/
example : MultiprocessorTaskOpenShopTwoMachinesReleaseMakespanFeasible (oneJob []) ∧
    ¬ WellFormed (oneJob []) ∧
    multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec (bitEncode (oneJob [])) = false := by
  have hw : ¬ WellFormed (oneJob []) := fun h => absurd h.2 (by decide)
  refine ⟨⟨fun _ s => s, by rw [oneJob_p]; exact two_stage_schedule, by decide, by
    rw [oneJob_p]; unfold completionTime; decide⟩, hw, ?_⟩
  simp [multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec [true] = false := by
  have h : bitDecode (α := MultiprocessorTaskOpenShopTwoMachinesReleaseMakespanInstance) [true] =
    none := rfl
  simp [multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesReleaseMakespan
