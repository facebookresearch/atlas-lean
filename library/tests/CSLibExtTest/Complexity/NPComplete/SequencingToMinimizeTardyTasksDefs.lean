/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SequencingToMinimizeTardyTasksDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeTardyTasks

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SequencingToMinimizeTardyTasksInstance) :
    sequencingToMinimizeTardyTasksDec (bitEncode i) = true ↔
      WellFormed i ∧ SequencingToMinimizeTardyTasksFeasible i := by
  simp [sequencingToMinimizeTardyTasksDec, bitDecode_bitEncode]

/-- Unit tasks, each due at time `1`, no pairs, and the bound `K`. -/
private abbrev units (n K : ℕ) : SequencingToMinimizeTardyTasksInstance :=
  (List.replicate n (1, 1), [], K)

/-- An instance without pairs is well formed when `0 < K ≤ n`. -/
private theorem units_two_wellFormed : WellFormed (units 2 1) := by
  have h : (∀ a, ¬ Prec (units 2 1) a a) ∧
      ∀ a b c, Prec (units 2 1) a b → Prec (units 2 1) b c → Prec (units 2 1) a c := by
    unfold Prec; decide
  exact ⟨by decide, by decide, by decide, by decide, { irrefl := h.1, trans := h.2 }⟩

/-- `units 3 1` is well formed. -/
private theorem units_three_wellFormed : WellFormed (units 3 1) := by
  have h : (∀ a, ¬ Prec (units 3 1) a a) ∧
      ∀ a b c, Prec (units 3 1) a b → Prec (units 3 1) b c → Prec (units 3 1) a c := by
    unfold Prec; decide
  exact ⟨by decide, by decide, by decide, by decide, { irrefl := h.1, trans := h.2 }⟩

/-- Of two unit tasks due at `1`, the one started at `1` is the only tardy one. -/
private theorem units_two_feasible : SequencingToMinimizeTardyTasksFeasible (units 2 1) :=
  ⟨![0, 1], by unfold IsOneProcessorSchedule length; decide, by unfold Prec; decide,
    by unfold deadline length; decide⟩

/-- Of three unit tasks due at `1`, only the one started at `0` is on time, so two are tardy. -/
private theorem units_three_infeasible : ¬ SequencingToMinimizeTardyTasksFeasible (units 3 1) := by
  rintro ⟨σ, ⟨hi, -⟩, -, hk⟩
  have hl : ∀ t, length (units 3 1) t = 1 ∧ deadline (units 3 1) t = 1 := by
    unfold length deadline; decide
  have hc : (Finset.univ.filter fun t => deadline (units 3 1) t < σ t + length (units 3 1) t)ᶜ.card
      ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
      (hl a).1, (hl a).2, (hl b).1, (hl b).2] at ha hb
    exact hi (by omega)
  have hs := Finset.card_add_card_compl
    (Finset.univ.filter fun t => deadline (units 3 1) t < σ t + length (units 3 1) t)
  simp only [Fintype.card_fin, List.length_replicate] at hs
  have hk' : (Finset.univ.filter fun t => deadline (units 3 1) t < σ t + length (units 3 1) t).card
      ≤ 1 := hk
  omega

/-- The decision problem accepts the encoding of `units 2 1`. -/
example : sequencingToMinimizeTardyTasksDec (bitEncode (units 2 1)) = true := by
  simp [sequencingToMinimizeTardyTasksDec, bitDecode_bitEncode, units_two_wellFormed,
    units_two_feasible]

/-- It rejects the encoding of the well-formed instance `units 3 1`. -/
example : WellFormed (units 3 1) ∧
    sequencingToMinimizeTardyTasksDec (bitEncode (units 3 1)) = false :=
  ⟨units_three_wellFormed, by
    simp [sequencingToMinimizeTardyTasksDec, bitDecode_bitEncode, units_three_infeasible]⟩

/-- Malformed: the bound `0`. The feasibility predicate alone accepts the instance, its one task
being on time. -/
example : SequencingToMinimizeTardyTasksFeasible (units 1 0) ∧ ¬ WellFormed (units 1 0) ∧
    sequencingToMinimizeTardyTasksDec (bitEncode (units 1 0)) = false := by
  have hw : ¬ WellFormed (units 1 0) := fun h => absurd h.2.1 (by decide)
  refine ⟨⟨fun _ => 0, by unfold IsOneProcessorSchedule length; decide, by unfold Prec; decide,
    by unfold deadline length; decide⟩, hw, ?_⟩
  simp [sequencingToMinimizeTardyTasksDec, bitDecode_bitEncode, hw]

/-- Malformed: the bound `2` exceeds the number of tasks `1`. -/
example : ¬ WellFormed (units 1 2) := fun h => absurd h.2.2.1 (by decide)

/-- Malformed: a task of length `0`. -/
example : ¬ WellFormed (([(0, 1)], [], 1) : SequencingToMinimizeTardyTasksInstance) :=
  fun h => absurd (h.1 (0, 1) (by simp)).1 (by decide)

/-- A task completing exactly at its deadline is not tardy. -/
example : (Finset.univ.filter fun t =>
    deadline (units 1 1) t < (fun _ => 0) t + length (units 1 1) t).card = 0 := by
  unfold deadline length; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : sequencingToMinimizeTardyTasksDec [true] = false := by
  have h : bitDecode (α := SequencingToMinimizeTardyTasksInstance) [true] = none := rfl
  simp [sequencingToMinimizeTardyTasksDec, h]

end MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeTardyTasks
