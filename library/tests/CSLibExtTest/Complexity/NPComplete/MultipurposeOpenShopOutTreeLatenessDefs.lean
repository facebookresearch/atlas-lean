/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLatenessDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLateness

open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopPrecedenceSchedule)
open MultipurposeFlowShopOutTreeLateness
  (MultipurposeFlowShopOutTreeLatenessInstance Job Stage dueDate bound WellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeFlowShopOutTreeLatenessInstance) :
    multipurposeOpenShopOutTreeLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeOpenShopOutTreeLatenessFeasible i := by
  simp [multipurposeOpenShopOutTreeLatenessDec, bitDecode_bitEncode]

/-- The empty relation is a strict order. -/
private theorem strictOrder_nil (n : ℕ) :
    IsStrictOrder (Fin n) (MultipurposeFlowShopPrecedenceMakespan.Prec []) where
  irrefl a h := by simp [MultipurposeFlowShopPrecedenceMakespan.Prec] at h
  trans a b c h := by simp [MultipurposeFlowShopPrecedenceMakespan.Prec] at h

/-- One unit job on one machine with due date `d` and lateness bound `L`. -/
private abbrev one (d L : ℕ × ℕ) : MultipurposeFlowShopOutTreeLatenessInstance :=
  (1, [[0]], [d], [], L)

/-- `one d L` is well formed. -/
private theorem one_wellFormed (d L : ℕ × ℕ) : WellFormed (one d L) := by
  refine ⟨by dsimp only [one, MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed]; decide,
    List.cons_ne_nil _ _, ⟨by simp, strictOrder_nil 1⟩, ?_⟩
  intro k a b ha hb
  exact absurd ha.1 (by simp [MultipurposeFlowShopPrecedenceMakespan.Prec])

/-- The single schedule `σ = 0` of one unit job on one machine. -/
private theorem one_schedule :
    IsMPMOpenShopPrecedenceSchedule (n := 1) 1 [[0]] [] (fun _ _ => 0) (fun _ _ => 0) := by
  unfold IsMPMOpenShopPrecedenceSchedule
    MultipurposeOpenShopPrecedenceMakespan.IsMPMOpenShopSchedule completionTime
    MultipurposeFlowShopPrecedenceMakespan.Prec
  decide

/-- With due date `1` the job completing at `1` is on time. -/
private theorem due_one_feasible :
    MultipurposeOpenShopOutTreeLatenessFeasible (one (1, 0) (0, 0)) :=
  ⟨fun _ _ => 0, fun _ _ => 0, one_schedule, by unfold completionTime dueDate bound; decide⟩

/-- With due date `0` the job completes at `1` or later, lateness at least `1 > 0`. -/
private theorem due_zero_infeasible :
    ¬ MultipurposeOpenShopOutTreeLatenessFeasible (one (0, 0) (0, 0)) := by
  rintro ⟨σ, a, -, hK⟩
  have c0 : σ 0 0 + 1 ≤ completionTime (fun _ _ => 1) σ 0 :=
    Finset.le_sup (f := fun s => σ 0 s + 1) (Finset.mem_univ 0)
  have h := hK 0
  simp only [dueDate, bound] at h
  change (completionTime (fun _ _ => 1) σ 0 : ℤ) - ((0 : ℕ) - (0 : ℕ) : ℤ) ≤ (0 : ℕ) - (0 : ℕ) at h
  omega

/-- The decision problem accepts the encoding of `one (1, 0) (0, 0)`. -/
example : multipurposeOpenShopOutTreeLatenessDec (bitEncode (one (1, 0) (0, 0))) = true := by
  simp [multipurposeOpenShopOutTreeLatenessDec, bitDecode_bitEncode, one_wellFormed,
    due_one_feasible]

/-- It rejects the encoding of the well-formed instance `one (0, 0) (0, 0)`. -/
example : WellFormed (one (0, 0) (0, 0)) ∧
    multipurposeOpenShopOutTreeLatenessDec (bitEncode (one (0, 0) (0, 0))) = false :=
  ⟨one_wellFormed _ _, by
    simp [multipurposeOpenShopOutTreeLatenessDec, bitDecode_bitEncode, due_zero_infeasible]⟩

/-- Convention: due date `(2, 0) = 2` and bound `(0, 1) = -1` accept lateness `1 - 2 = -1`. -/
example : MultipurposeOpenShopOutTreeLatenessFeasible (one (2, 0) (0, 1)) :=
  ⟨fun _ _ => 0, fun _ _ => 0, one_schedule, by unfold completionTime dueDate bound; decide⟩

/-- Malformed: no jobs. The feasibility predicate holds vacuously; `WellFormed` rejects it. -/
example : MultipurposeOpenShopOutTreeLatenessFeasible (1, [[0]], [], [], (0, 0)) ∧
    ¬ WellFormed ((1, [[0]], [], [], (0, 0)) : MultipurposeFlowShopOutTreeLatenessInstance) ∧
    multipurposeOpenShopOutTreeLatenessDec (bitEncode ((1, [[0]], [], [], (0, 0)) :
      MultipurposeFlowShopOutTreeLatenessInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[0]], [], [], (0, 0)) :
      MultipurposeFlowShopOutTreeLatenessInstance) := fun h => h.2.1 rfl
  refine ⟨⟨fun j => j.elim0, fun j => j.elim0, ⟨⟨fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0⟩, fun j => j.elim0⟩, fun j => j.elim0⟩, hw, ?_⟩
  simp [multipurposeOpenShopOutTreeLatenessDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeOpenShopOutTreeLatenessDec [true] = false := by
  have h : bitDecode (α := MultipurposeFlowShopOutTreeLatenessInstance) [true] = none := rfl
  simp [multipurposeOpenShopOutTreeLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLateness
