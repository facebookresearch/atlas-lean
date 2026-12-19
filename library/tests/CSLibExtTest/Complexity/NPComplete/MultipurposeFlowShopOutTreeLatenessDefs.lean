/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLatenessDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLateness

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed Prec PrecedenceWellFormed
  IsPrecedenceSchedule completionTime)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeFlowShopOutTreeLatenessInstance) :
    multipurposeFlowShopOutTreeLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeFlowShopOutTreeLatenessFeasible i := by
  simp [multipurposeFlowShopOutTreeLatenessDec, bitDecode_bitEncode]

/-- The empty relation is a strict order. -/
private theorem strictOrder_nil (n : ℕ) : IsStrictOrder (Fin n) (Prec []) where
  irrefl a h := by simp [Prec] at h
  trans a b c h := by simp [Prec] at h

/-- One unit job on one machine with due date `d` and lateness bound `L`, both integers as
`(positive part, negative part)` pairs. -/
private abbrev one (d L : ℕ × ℕ) : MultipurposeFlowShopOutTreeLatenessInstance :=
  (1, [[0]], [d], [], L)

/-- `one d L` is well formed. -/
private theorem one_wellFormed (d L : ℕ × ℕ) : WellFormed (one d L) := by
  refine ⟨by dsimp only [one, StagesWellFormed]; decide, List.cons_ne_nil _ _,
    ⟨by simp, strictOrder_nil 1⟩, ?_⟩
  intro k a b ha hb
  exact absurd ha.1 (by simp [Prec])

/-- The single schedule `σ = 0` of one unit job on one machine. -/
private theorem one_schedule :
    IsPrecedenceSchedule (n := 1) 1 [[0]] [] (fun _ _ => 0) (fun _ _ => 0) := by
  unfold IsPrecedenceSchedule MultipurposeFlowShopPrecedenceMakespan.IsMPMFlowShopSchedule
    completionTime Prec
  decide

/-- With due date `1` the job completing at `1` is on time. -/
private theorem due_one_feasible :
    MultipurposeFlowShopOutTreeLatenessFeasible (one (1, 0) (0, 0)) :=
  ⟨fun _ _ => 0, fun _ _ => 0, one_schedule, by unfold completionTime dueDate bound; decide⟩

/-- With due date `0` the job completes at `1` or later, lateness at least `1 > 0`. -/
private theorem due_zero_infeasible :
    ¬ MultipurposeFlowShopOutTreeLatenessFeasible (one (0, 0) (0, 0)) := by
  rintro ⟨σ, a, -, hK⟩
  have c0 : σ 0 0 + 1 ≤ completionTime (fun _ _ => 1) σ 0 :=
    Finset.le_sup (f := fun s => σ 0 s + 1) (Finset.mem_univ 0)
  have h := hK 0
  simp only [dueDate, bound] at h
  change (completionTime (fun _ _ => 1) σ 0 : ℤ) - ((0 : ℕ) - (0 : ℕ) : ℤ) ≤ (0 : ℕ) - (0 : ℕ) at h
  omega

/-- The decision problem accepts the encoding of `one (1, 0) (0, 0)`. -/
example : multipurposeFlowShopOutTreeLatenessDec (bitEncode (one (1, 0) (0, 0))) = true := by
  simp [multipurposeFlowShopOutTreeLatenessDec, bitDecode_bitEncode, one_wellFormed,
    due_one_feasible]

/-- It rejects the encoding of the well-formed instance `one (0, 0) (0, 0)`. -/
example : WellFormed (one (0, 0) (0, 0)) ∧
    multipurposeFlowShopOutTreeLatenessDec (bitEncode (one (0, 0) (0, 0))) = false :=
  ⟨one_wellFormed _ _, by
    simp [multipurposeFlowShopOutTreeLatenessDec, bitDecode_bitEncode, due_zero_infeasible]⟩

/-- Convention: due date `(2, 0) = 2` and bound `(0, 1) = -1` accept lateness `1 - 2 = -1`. -/
example : MultipurposeFlowShopOutTreeLatenessFeasible (one (2, 0) (0, 1)) :=
  ⟨fun _ _ => 0, fun _ _ => 0, one_schedule, by unfold completionTime dueDate bound; decide⟩

/-- The out-tree instance with the given pairs on three jobs. -/
private abbrev three (prs : List (ℕ × ℕ)) : MultipurposeFlowShopOutTreeLatenessInstance :=
  (1, [[0]], [(0, 0), (0, 0), (0, 0)], prs, (0, 0))

/-- The precedence must be an out-tree: job `2` with the two immediate predecessors `0` and `1`
is rejected, and job `0` with the two immediate successors `1` and `2` is accepted. -/
example : ¬ (∀ k a b, ImmediatePredecessor (three [(0, 2), (1, 2)]) a k →
      ImmediatePredecessor (three [(0, 2), (1, 2)]) b k → a = b) ∧
    (∀ k a b, ImmediatePredecessor (three [(0, 1), (0, 2)]) a k →
      ImmediatePredecessor (three [(0, 1), (0, 2)]) b k → a = b) := by
  refine ⟨fun h => absurd (h 2 0 1 ⟨by simp [Prec], by unfold Prec; decide⟩
    ⟨by simp [Prec], by unfold Prec; decide⟩) (by decide), fun k a b ha hb => ?_⟩
  have h1 := ha.1
  have h2 := hb.1
  simp [Prec] at h1 h2
  exact Fin.ext (by omega)

/-- Malformed: no jobs. The feasibility predicate holds vacuously; `WellFormed` rejects it. -/
example : MultipurposeFlowShopOutTreeLatenessFeasible (1, [[0]], [], [], (0, 0)) ∧
    ¬ WellFormed ((1, [[0]], [], [], (0, 0)) : MultipurposeFlowShopOutTreeLatenessInstance) ∧
    multipurposeFlowShopOutTreeLatenessDec (bitEncode ((1, [[0]], [], [], (0, 0)) :
      MultipurposeFlowShopOutTreeLatenessInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[0]], [], [], (0, 0)) :
      MultipurposeFlowShopOutTreeLatenessInstance) := fun h => h.2.1 rfl
  refine ⟨⟨fun j => j.elim0, fun j => j.elim0, ⟨⟨fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0⟩, fun j => j.elim0⟩, fun j => j.elim0⟩, hw, ?_⟩
  simp [multipurposeFlowShopOutTreeLatenessDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeFlowShopOutTreeLatenessDec [true] = false := by
  have h : bitDecode (α := MultipurposeFlowShopOutTreeLatenessInstance) [true] = none := rfl
  simp [multipurposeFlowShopOutTreeLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLateness
