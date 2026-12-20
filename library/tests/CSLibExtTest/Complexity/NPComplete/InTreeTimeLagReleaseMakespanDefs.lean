/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.InTreeTimeLagReleaseMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.InTreeTimeLagReleaseMakespan

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two jobs released at `0`, the pairs `ps`, time lag `1`, and bound `K`. -/
private abbrev lag (ps : List (ℕ × ℕ)) (K : ℕ) : InTreeTimeLagReleaseMakespanInstance :=
  ([0, 0], ps, 1, K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : InTreeTimeLagReleaseMakespanInstance) :
    inTreeTimeLagReleaseMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ InTreeTimeLagReleaseMakespanFeasible i := by
  simp [inTreeTimeLagReleaseMakespanDec, bitDecode_bitEncode]

/-- The raw tuple: the number of jobs is the length of the release-date list, and `releaseDate`
reads it. -/
example : Job ([4, 7, 9], [], 0, 0) = Fin 3 ∧
    releaseDate ([4, 7, 9], [], 0, 0) ⟨1, by decide⟩ = 7 := ⟨rfl, rfl⟩

/-- The chain `0 → 1` with either pair list `[(0, 1)]` or `[(0, 1), (0, 1)]` is well formed: a
pair listed twice is allowed. -/
private theorem lag_wellFormed (ps : List (ℕ × ℕ)) (K : ℕ)
    (h : (ps, K) = ([(0, 1)], 3) ∨ (ps, K) = ([(0, 1)], 2) ∨ (ps, K) = ([(0, 1), (0, 1)], 3)) :
    WellFormed (lag ps K) := by
  rcases h with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
  · refine ⟨by decide, { irrefl := ?_, trans := ?_ }, ?_⟩
    · unfold Prec; decide
    · unfold Prec; decide
    · unfold ImmediatePredecessor Prec; decide

/-- Job `0` at `0` and job `1` at `2`, one idle unit for the lag: makespan `3`. -/
private theorem lag_three_feasible : InTreeTimeLagReleaseMakespanFeasible (lag [(0, 1)] 3) :=
  ⟨fun j => 2 * j.1, by unfold IsOneProcessorSchedule; decide, by decide,
    by unfold Prec; decide, by decide⟩

/-- The lag puts job `1` at `2` or later, so the makespan is at least `3`. -/
private theorem lag_two_infeasible :
    ¬ InTreeTimeLagReleaseMakespanFeasible (lag [(0, 1)] 2) := by
  rintro ⟨σ, -, -, hlag, hK⟩
  have h := hlag 0 1 (by unfold Prec; decide)
  have k := hK 1
  change σ 0 + 1 + 1 ≤ σ 1 at h
  change σ 1 + 1 ≤ 2 at k
  omega

/-- A job cannot start before its release date: released at `2`, it ends at `3 > 2`. -/
example : ¬ InTreeTimeLagReleaseMakespanFeasible ([2], [], 0, 2) := by
  rintro ⟨σ, -, hr, -, hK⟩
  have r := hr ⟨0, by decide⟩
  have k := hK ⟨0, by decide⟩
  change 2 ≤ σ ⟨0, _⟩ at r
  change σ ⟨0, _⟩ + 1 ≤ 2 at k
  omega

/-- The decision problem accepts the encoding of the chain with bound `3`, also with its pair
listed twice. -/
example : inTreeTimeLagReleaseMakespanDec (bitEncode (lag [(0, 1)] 3)) = true ∧
    inTreeTimeLagReleaseMakespanDec (bitEncode (lag [(0, 1), (0, 1)] 3)) = true := by
  have hf : InTreeTimeLagReleaseMakespanFeasible (lag [(0, 1), (0, 1)] 3) :=
    ⟨fun j => 2 * j.1, by unfold IsOneProcessorSchedule; decide, by decide,
      by unfold Prec; decide, by decide⟩
  simp [inTreeTimeLagReleaseMakespanDec, bitDecode_bitEncode, lag_wellFormed _ _ (.inl rfl),
    lag_wellFormed _ _ (.inr (.inr rfl)), lag_three_feasible, hf]

/-- It rejects the encoding of the well-formed chain with bound `2`. -/
example : WellFormed (lag [(0, 1)] 2) ∧
    inTreeTimeLagReleaseMakespanDec (bitEncode (lag [(0, 1)] 2)) = false :=
  ⟨lag_wellFormed _ _ (.inr (.inl rfl)), by
    simp [inTreeTimeLagReleaseMakespanDec, bitDecode_bitEncode, lag_two_infeasible]⟩

/-- Malformed but feasible: a pair naming job `5`, beyond the two jobs, constrains nothing, and
the decision problem rejects the instance only through `WellFormed`. -/
example : InTreeTimeLagReleaseMakespanFeasible (lag [(0, 5)] 2) ∧
    inTreeTimeLagReleaseMakespanDec (bitEncode (lag [(0, 5)] 2)) = false := by
  have hw : ¬ WellFormed (lag [(0, 5)] 2) :=
    fun h => absurd (h.1 (0, 5) (by decide)).2 (by decide)
  refine ⟨⟨fun j => j.1, by unfold IsOneProcessorSchedule; decide, by decide,
    by unfold Prec; decide, by decide⟩, ?_⟩
  simp [inTreeTimeLagReleaseMakespanDec, bitDecode_bitEncode, hw]

/-- Malformed: a pair `(0, 0)`, pairs `0 → 1 → 2` without their transitive closure, or two
immediate successors of job `0` (an out-tree). -/
example : ¬ WellFormed (lag [(0, 0)] 5) ∧
    ¬ WellFormed (([0, 0, 0], [(0, 1), (1, 2)], 1, 9) : InTreeTimeLagReleaseMakespanInstance) ∧
    ¬ WellFormed
      (([0, 0, 0], [(0, 1), (0, 2)], 1, 9) : InTreeTimeLagReleaseMakespanInstance) := by
  refine ⟨fun h => h.2.1.irrefl 0 (by unfold Prec; decide), fun h => ?_, fun h => ?_⟩
  · exact absurd (h.2.1.trans ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      (by unfold Prec; decide) (by unfold Prec; decide)) (by unfold Prec; decide)
  · exact absurd (h.2.2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      (by unfold ImmediatePredecessor Prec; decide)
      (by unfold ImmediatePredecessor Prec; decide)) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : inTreeTimeLagReleaseMakespanDec [true] = false := by
  have h : bitDecode (α := InTreeTimeLagReleaseMakespanInstance) [true] = none := rfl
  simp [inTreeTimeLagReleaseMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.InTreeTimeLagReleaseMakespan
