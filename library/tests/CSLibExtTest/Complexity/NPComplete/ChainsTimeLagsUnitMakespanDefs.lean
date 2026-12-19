/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespan

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two unit jobs and the pair `0 → 1` with time lag `1`; bound `K`. -/
private abbrev lagged (K : ℕ) : ChainsTimeLagsUnitMakespanInstance := ([1, 1], [(0, 1, 1)], K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : ChainsTimeLagsUnitMakespanInstance) :
    chainsTimeLagsUnitMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ ChainsTimeLagsUnitMakespanFeasible i := by
  simp [chainsTimeLagsUnitMakespanDec, bitDecode_bitEncode]

/-- The only listed pair is `0 → 1`. -/
private theorem lagged_arc (K : ℕ) (a b : Job (lagged K)) (h : Arc (lagged K) a b) :
    (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
  obtain ⟨l, hl⟩ := h
  simp only [List.mem_singleton, Prod.mk.injEq] at hl
  exact ⟨hl.1, hl.2.1⟩

/-- The single lagged pair is a chain without cycles. -/
private theorem lagged_wellFormed (K : ℕ) : WellFormed (lagged K) := by
  refine ⟨by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
    by dsimp only; decide, fun j h => ?_⟩
  have htrans : ∀ a b, Relation.TransGen (Arc (lagged K)) a b → (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
    intro a b h
    induction h with
    | single h => exact lagged_arc K _ _ h
    | tail _ h ih => exact ⟨ih.1, (lagged_arc K _ _ h).2⟩
  have := htrans j j h
  omega

/-- The lag condition for `σ = (0, s)` holds exactly when `2 ≤ s`. -/
private theorem lagged_lag (K s : ℕ) (hs : 2 ≤ s) :
    ∀ j k : Job (lagged K), ∀ l, ((j : ℕ), (k : ℕ), l) ∈ (lagged K).2.1 →
      (fun j : Job (lagged K) => if j.1 = 0 then 0 else s) j + processingTime (lagged K) j + l ≤
        (fun j : Job (lagged K) => if j.1 = 0 then 0 else s) k := by
  intro j k l h
  simp only [List.mem_singleton, Prod.mk.injEq] at h
  obtain ⟨hj, hk, rfl⟩ := h
  have hp : processingTime (lagged K) j = 1 := by
    rw [show j = ⟨0, Nat.zero_lt_two⟩ from Fin.ext hj]; rfl
  have hk0 : ¬ (k : ℕ) = 0 := by omega
  simp only [hj, hk0, hp, ite_true, ite_false]
  omega

/-- Job `0` at time `0`, then the lag, then job `1` at time `2`: makespan `3`. -/
private theorem lagged_three_feasible : ChainsTimeLagsUnitMakespanFeasible (lagged 3) :=
  ⟨fun j => if j.1 = 0 then 0 else 2, by unfold IsOneProcessorSchedule; decide,
    lagged_lag 3 2 le_rfl, by decide⟩

/-- The lag forces job `1` to start at `2` or later, so the makespan is at least `3`. -/
private theorem lagged_two_infeasible : ¬ ChainsTimeLagsUnitMakespanFeasible (lagged 2) := by
  rintro ⟨σ, -, hlag, hK⟩
  have h := hlag ⟨0, by decide⟩ ⟨1, by decide⟩ 1 (by decide)
  have k := hK ⟨1, by decide⟩
  change σ _ + 1 + 1 ≤ σ _ at h
  change σ _ + 1 ≤ 2 at k
  omega

/-- Without the lag the two jobs fit in makespan `2`. -/
example : ChainsTimeLagsUnitMakespanFeasible ([1, 1], [], 2) :=
  ⟨fun j => j.1, by unfold IsOneProcessorSchedule; decide, by simp, by decide⟩

/-- The decision problem accepts the encoding of `lagged 3`. -/
example : chainsTimeLagsUnitMakespanDec (bitEncode (lagged 3)) = true := by
  simp [chainsTimeLagsUnitMakespanDec, bitDecode_bitEncode, lagged_wellFormed,
    lagged_three_feasible]

/-- It rejects the encoding of the well-formed instance `lagged 2`. -/
example : WellFormed (lagged 2) ∧ chainsTimeLagsUnitMakespanDec (bitEncode (lagged 2)) = false :=
  ⟨lagged_wellFormed 2, by
    simp [chainsTimeLagsUnitMakespanDec, bitDecode_bitEncode, lagged_two_infeasible]⟩

/-- Malformed but feasible: a job of processing time `2` still has a schedule within the bound,
and the decision problem rejects it only through `WellFormed`. -/
example : ChainsTimeLagsUnitMakespanFeasible ([2], [], 2) ∧
    chainsTimeLagsUnitMakespanDec
      (bitEncode (([2], [], 2) : ChainsTimeLagsUnitMakespanInstance)) = false := by
  have hw : ¬ WellFormed (([2], [], 2) : ChainsTimeLagsUnitMakespanInstance) :=
    fun h => absurd (h.1 2 (by decide)) (by decide)
  refine ⟨⟨fun _ => 0, by unfold IsOneProcessorSchedule; decide, by simp, by decide⟩, ?_⟩
  simp [chainsTimeLagsUnitMakespanDec, bitDecode_bitEncode, hw]

/-- Malformed: a pair naming a missing job, two pairs leaving one job (not a chain), two pairs
entering one job, or a cycle `0 → 1 → 0`. -/
example : ¬ WellFormed (([1], [(0, 1, 0)], 5) : ChainsTimeLagsUnitMakespanInstance) ∧
    ¬ WellFormed (([1, 1, 1], [(0, 1, 0), (0, 2, 0)], 5) : ChainsTimeLagsUnitMakespanInstance) ∧
    ¬ WellFormed (([1, 1, 1], [(0, 2, 0), (1, 2, 0)], 5) : ChainsTimeLagsUnitMakespanInstance) ∧
    ¬ WellFormed (([1, 1], [(0, 1, 0), (1, 0, 0)], 5) : ChainsTimeLagsUnitMakespanInstance) := by
  refine ⟨fun h => absurd (h.2.1 (0, 1, 0) (by decide)).2 (by decide),
    fun h => absurd h.2.2.1 (by decide), fun h => absurd h.2.2.2.1 (by decide),
    fun h => h.2.2.2.2 ⟨0, by decide⟩ (.tail (b := (⟨1, by decide⟩ : Fin 2))
      (.single ⟨0, by decide⟩) ⟨0, by decide⟩)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : chainsTimeLagsUnitMakespanDec [true] = false := by
  have h : bitDecode (α := ChainsTimeLagsUnitMakespanInstance) [true] = none := rfl
  simp [chainsTimeLagsUnitMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespan
