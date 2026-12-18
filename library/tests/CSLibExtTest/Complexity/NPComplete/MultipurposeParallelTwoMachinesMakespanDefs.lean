/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesMakespan

open MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance Operation opLength IsMPMJobShopSchedule MPMWellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MPMJobShopInstance) :
    multipurposeParallelTwoMachinesMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeParallelTwoMachinesMakespanFeasible i := by
  simp [multipurposeParallelTwoMachinesMakespanDec, bitDecode_bitEncode]

/-- The operation of the one-operation job `j`. -/
private abbrev op (i : MPMJobShopInstance) (j : Fin i.2.1.length)
    (h : 0 < (i.2.1.get j).length) : Operation i :=
  ⟨j, ⟨0, h⟩⟩

/-- Two unit operations that may only use machine `1` do not overlap in an MPM schedule. -/
private theorem shared_machine (i : MPMJobShopInstance) (a σ : Operation i → ℕ)
    (h : IsMPMJobShopSchedule i a σ) (t t' : Operation i) (hne : t ≠ t')
    (ht : MultiPurposeJobShopThreeJobs.eligible i t = [1])
    (ht' : MultiPurposeJobShopThreeJobs.eligible i t' = [1])
    (lt : opLength i t = 1) (lt' : opLength i t' = 1) :
    σ t + 1 ≤ σ t' ∨ σ t' + 1 ≤ σ t := by
  have ma := h.1 t
  have mb := h.1 t'
  rw [ht, List.mem_singleton] at ma
  rw [ht', List.mem_singleton] at mb
  have := h.2.1 t t' hne (ma.trans mb.symm) (by omega) (by omega)
  rwa [lt, lt'] at this

/-- Two one-operation jobs: job `0` may use machine `1` or `2`, job `1` machine `1` only; bound
`K`. -/
private abbrev flex (K : ℕ) : MPMJobShopInstance := (2, [[(1, [1, 2])], [(1, [1])]], K)

/-- Two one-operation jobs that both need machine `1`; bound `K`. -/
private abbrev clash (K : ℕ) : MPMJobShopInstance := (2, [[(1, [1])], [(1, [1])]], K)

/-- Job `0` runs on machine `2` and job `1` on machine `1`, both at time `0`. -/
private theorem flex_feasible : MultipurposeParallelTwoMachinesMakespanFeasible (flex 1) :=
  ⟨fun t => if (t.1 : ℕ) = 0 then 2 else 1, fun _ => 0,
    by unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide,
    by unfold opLength; decide⟩

/-- Both jobs share machine `1`, so one of them completes at time `2` or later. -/
private theorem clash_infeasible : ¬ MultipurposeParallelTwoMachinesMakespanFeasible (clash 1) := by
  rintro ⟨a, σ, h, hK⟩
  have := shared_machine _ a σ h (op _ ⟨0, by decide⟩ (by decide)) (op _ ⟨1, by decide⟩ (by decide))
    (by decide) rfl rfl rfl rfl
  have h0 := hK (op _ ⟨0, by decide⟩ (by decide))
  have h1 := hK (op _ ⟨1, by decide⟩ (by decide))
  change σ _ + 1 ≤ 1 at h0 h1
  omega

/-- The decision problem accepts the encoding of `flex 1`. -/
example : multipurposeParallelTwoMachinesMakespanDec (bitEncode (flex 1)) = true := by
  have hw : WellFormed (flex 1) := by unfold WellFormed MPMWellFormed; decide
  simp [multipurposeParallelTwoMachinesMakespanDec, bitDecode_bitEncode, hw, flex_feasible]

/-- It rejects the encoding of the well-formed instance `clash 1`, which `clash 2` repairs. -/
example : WellFormed (clash 1) ∧
    multipurposeParallelTwoMachinesMakespanDec (bitEncode (clash 1)) = false ∧
    MultipurposeParallelTwoMachinesMakespanFeasible (clash 2) := by
  refine ⟨by unfold WellFormed MPMWellFormed; decide, by
    simp [multipurposeParallelTwoMachinesMakespanDec, bitDecode_bitEncode, clash_infeasible], ?_⟩
  exact ⟨fun _ => 1, fun t => t.1, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide,
    by unfold opLength; decide⟩

/-- Malformed: a job of two operations, though the instance is feasible. -/
example : MultipurposeParallelTwoMachinesMakespanFeasible ((2, [[(1, [1]), (1, [2])]], 2) :
      MPMJobShopInstance) ∧
    ¬ WellFormed ((2, [[(1, [1]), (1, [2])]], 2) : MPMJobShopInstance) :=
  ⟨⟨fun t => t.2 + 1, fun t => t.2, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide,
    by unfold opLength; decide⟩, by unfold WellFormed MPMWellFormed; decide⟩

/-- Malformed: three machines, machine `3` with two machines, or no eligible machine. -/
example : ¬ WellFormed ((3, [[(1, [1])]], 1) : MPMJobShopInstance) ∧
    ¬ WellFormed ((2, [[(1, [3])]], 1) : MPMJobShopInstance) ∧
    ¬ WellFormed ((2, [[(1, [])]], 1) : MPMJobShopInstance) := by
  unfold WellFormed MPMWellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeParallelTwoMachinesMakespanDec [true] = false := by
  have h : bitDecode (α := MPMJobShopInstance) [true] = none := rfl
  simp [multipurposeParallelTwoMachinesMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesMakespan
