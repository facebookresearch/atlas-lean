/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobs

open MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance Operation opLength eligible MPMWellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MPMJobShopInstance) :
    multiprocessorTaskJobShopThreeJobsDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiprocessorTaskJobShopThreeJobsFeasible i := by
  simp [multiprocessorTaskJobShopThreeJobsDec, bitDecode_bitEncode]

/-- Three one-task jobs on machines `1`, `2`, `3`; makespan bound `K`. -/
private abbrev apart (K : ℕ) : MPMJobShopInstance := (3, [[(1, [1])], [(1, [2])], [(1, [3])]], K)

/-- Job `0`'s task needs machines `1` and `2` at once, job `1`'s machine `2`; bound `K`. -/
private abbrev shared (K : ℕ) : MPMJobShopInstance :=
  (3, [[(1, [1, 2])], [(1, [2])], [(1, [3])]], K)

/-- Tasks on different machines all run at time `0`. -/
private theorem apart_feasible : MultiprocessorTaskJobShopThreeJobsFeasible (apart 1) :=
  ⟨fun _ => 0, by unfold IsMPTJobShopSchedule eligible opLength; decide,
    by unfold opLength; decide⟩

/-- A task occupies every machine of its set, so job `0` blocks machine `2` for job `1`. -/
private theorem shared_infeasible : ¬ MultiprocessorTaskJobShopThreeJobsFeasible (shared 1) := by
  rintro ⟨σ, h, hK⟩
  have := h.1 ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ (by decide)
    ⟨2, by decide, by decide⟩ (by decide) (by decide)
  have h0 := hK ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have h1 := hK ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  change σ _ + 1 ≤ 1 at h0 h1
  change σ _ + 1 ≤ σ _ ∨ σ _ + 1 ≤ σ _ at this
  omega

/-- With bound `2`, job `1` waits for job `0`. -/
private theorem shared_two : MultiprocessorTaskJobShopThreeJobsFeasible (shared 2) :=
  ⟨fun t => if (t.1 : ℕ) = 1 then 1 else 0,
    by unfold IsMPTJobShopSchedule eligible opLength; decide,
    by unfold opLength; decide⟩

/-- The decision problem accepts the encodings of `apart 1` and `shared 2`. -/
example : multiprocessorTaskJobShopThreeJobsDec (bitEncode (apart 1)) = true ∧
    multiprocessorTaskJobShopThreeJobsDec (bitEncode (shared 2)) = true := by
  have hw : WellFormed (apart 1) := by unfold WellFormed MPMWellFormed; decide
  have hw' : WellFormed (shared 2) := by unfold WellFormed MPMWellFormed; decide
  exact ⟨by simp [multiprocessorTaskJobShopThreeJobsDec, bitDecode_bitEncode, hw, apart_feasible],
    by simp [multiprocessorTaskJobShopThreeJobsDec, bitDecode_bitEncode, hw', shared_two]⟩

/-- It rejects the encoding of the well-formed instance `shared 1`. -/
example : WellFormed (shared 1) ∧
    multiprocessorTaskJobShopThreeJobsDec (bitEncode (shared 1)) = false := by
  refine ⟨by unfold WellFormed MPMWellFormed; decide, ?_⟩
  simp [multiprocessorTaskJobShopThreeJobsDec, bitDecode_bitEncode, shared_infeasible]

/-- Malformed: two jobs, though they fit within the bound. -/
example : MultiprocessorTaskJobShopThreeJobsFeasible ((3, [[(1, [1])], [(1, [2])]], 1) :
      MPMJobShopInstance) ∧
    ¬ WellFormed ((3, [[(1, [1])], [(1, [2])]], 1) : MPMJobShopInstance) :=
  ⟨⟨fun _ => 0, by unfold IsMPTJobShopSchedule eligible opLength; decide,
    by unfold opLength; decide⟩, by unfold WellFormed MPMWellFormed; decide⟩

/-- Malformed: machine `4`, or two machines instead of three. -/
example : ¬ WellFormed ((3, [[(1, [4])], [(1, [2])], [(1, [3])]], 1) : MPMJobShopInstance) ∧
    ¬ WellFormed ((2, [[(1, [1])], [(1, [2])], [(1, [2])]], 1) : MPMJobShopInstance) := by
  unfold WellFormed MPMWellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiprocessorTaskJobShopThreeJobsDec [true] = false := by
  have h : bitDecode (α := MPMJobShopInstance) [true] = none := rfl
  simp [multiprocessorTaskJobShopThreeJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobs
