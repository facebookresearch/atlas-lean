/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitOpenShopNoWaitOutTreeMaxLatenessDefs

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitOutTreeMaxLateness

open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopOutTreeMaxLateness
  (UnitFlowShopOutTreeMaxLatenessInstance WellFormed toInt)
open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : UnitFlowShopOutTreeMaxLatenessInstance) :
    unitOpenShopNoWaitOutTreeMaxLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitOpenShopNoWaitOutTreeMaxLatenessFeasible i := by
  simp [unitOpenShopNoWaitOutTreeMaxLatenessDec, bitDecode_bitEncode]

open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan (Prec)

/-- A precedence path starts with an arc out of its first job and ends with an arc into its last
job. -/
private theorem path_ends {n : ℕ} (A : List (ℕ × ℕ)) {a b : Fin n}
    (h : Relation.TransGen (Prec A) a b) :
    (∃ x, ((a : ℕ), x) ∈ A) ∧ ∃ y, (y, (b : ℕ)) ∈ A := by
  induction h with
  | single h => exact ⟨⟨_, h⟩, ⟨_, h⟩⟩
  | tail _ h ih => exact ⟨ih.1, ⟨_, h⟩⟩

/-- Without arcs there is no precedence path. -/
private theorem no_path {n : ℕ} {a b : Fin n} (h : Relation.TransGen (Prec []) a b) : False := by
  obtain ⟨⟨x, hx⟩, -⟩ := path_ends _ h
  simp at hx

/-- With arcs `0 → 2` and `1 → 2` on three jobs, both arcs are immediate. -/
private theorem two_pred_imm (a : Fin 3)
    (hm : ((a : ℕ), (2 : ℕ)) ∈ ([(0, 2), (1, 2)] : List (ℕ × ℕ))) :
    Relation.TransGen (Prec [(0, 2), (1, 2)]) a ⟨2, by decide⟩ ∧
      ∀ c, ¬ (Relation.TransGen (Prec [(0, 2), (1, 2)]) a c ∧
        Relation.TransGen (Prec [(0, 2), (1, 2)]) c ⟨2, by decide⟩) := by
  refine ⟨.single hm, fun c ⟨h1, h2⟩ => ?_⟩
  obtain ⟨-, ⟨y, hy⟩⟩ := path_ends _ h1
  obtain ⟨⟨x, hx⟩, -⟩ := path_ends _ h2
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx hy
  omega

/-- Two machines and one unit job due at `d`, no arcs, lateness bound `0`. -/
private abbrev one (d : ℕ) : UnitFlowShopOutTreeMaxLatenessInstance :=
  (2, [([1, 1], (d, 0))], [], (0, 0))

private theorem one_wellFormed (d : ℕ) : WellFormed (one d) :=
  ⟨Nat.two_pos, by simp [UnitFlowShopPrecedenceMakespan.UnitJobs],
    ⟨by simp, fun j h => no_path h⟩, fun j a b ha _ => (no_path ha.1).elim⟩

/-- The job fills the slots `0` and `1` without a gap and is on time for `2`. -/
private theorem one_two : UnitOpenShopNoWaitOutTreeMaxLatenessFeasible (one 2) := by
  refine ⟨fun k _ => k.1, ?_, fun j => ⟨0, by revert j; decide⟩, by unfold toInt; decide⟩
  unfold IsUnitOpenShopSchedule Prec Function.Injective
  decide

/-- The no-wait window must hold both operations: slots `0` and `2` are two apart. -/
example (σ : Fin 2 → Fin 1 → ℕ) (h0 : σ 0 0 = 0) (h1 : σ 1 0 = 2) :
    ¬ ∃ s, ∀ k : Fin 2, s ≤ σ k 0 ∧ σ k 0 < s + 2 := by
  rintro ⟨s, hs⟩
  have a := hs 0
  have b := hs 1
  omega

/-- A job's two operations start at different times, so one ends at `2`, past the due date `1`. -/
private theorem one_late : ¬ UnitOpenShopNoWaitOutTreeMaxLatenessFeasible (one 1) := by
  rintro ⟨σ, ⟨-, hjob, -⟩, -, hL⟩
  have hne : σ ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ σ ⟨1, by decide⟩ ⟨0, by decide⟩ :=
    fun h => absurd (hjob ⟨0, by decide⟩ h) (by decide)
  have e0 := hL ⟨0, by decide⟩ ⟨0, by decide⟩
  have e1 := hL ⟨1, by decide⟩ ⟨0, by decide⟩
  change ((σ _ _ + 1 : ℕ) : ℤ) - ((1 : ℕ) - (0 : ℕ) : ℤ) ≤ (0 : ℕ) - (0 : ℕ) at e0 e1
  omega

/-- The decision problem accepts the encoding of `one 2`. -/
example : unitOpenShopNoWaitOutTreeMaxLatenessDec (bitEncode (one 2)) = true := by
  simp [unitOpenShopNoWaitOutTreeMaxLatenessDec, bitDecode_bitEncode, one_wellFormed, one_two]

/-- It rejects the encoding of the well-formed instance `one 1`. -/
example : WellFormed (one 1) ∧
    unitOpenShopNoWaitOutTreeMaxLatenessDec (bitEncode (one 1)) = false :=
  ⟨one_wellFormed 1, by
    simp [unitOpenShopNoWaitOutTreeMaxLatenessDec, bitDecode_bitEncode, one_late]⟩

/-- Malformed: an operation of length `2`, which the unit-time schedule ignores, so the instance
is feasible. -/
example : UnitOpenShopNoWaitOutTreeMaxLatenessFeasible (2, [([1, 2], (2, 0))], [], (0, 0)) ∧
    ¬ WellFormed ((2, [([1, 2], (2, 0))], [], (0, 0)) :
      UnitFlowShopOutTreeMaxLatenessInstance) := by
  refine ⟨⟨fun k _ => k.1, ?_, fun j => ⟨0, by revert j; decide⟩, by unfold toInt; decide⟩,
    fun h => absurd h.2.1 (by simp [UnitFlowShopPrecedenceMakespan.UnitJobs])⟩
  unfold IsUnitOpenShopSchedule Prec Function.Injective
  decide

/-- Malformed: job `2` has the two immediate predecessors `0` and `1`, which is no out-tree. -/
example : ¬ WellFormed ((2, [([1, 1], (9, 0)), ([1, 1], (9, 0)), ([1, 1], (9, 0))],
    [(0, 2), (1, 2)], (0, 0)) : UnitFlowShopOutTreeMaxLatenessInstance) := by
  rintro ⟨-, -, -, h⟩
  have := h ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (two_pred_imm _ (by simp))
    (two_pred_imm _ (by simp))
  exact absurd this (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitOpenShopNoWaitOutTreeMaxLatenessDec [true] = false := by
  have h : bitDecode (α := UnitFlowShopOutTreeMaxLatenessInstance) [true] = none := rfl
  simp [unitOpenShopNoWaitOutTreeMaxLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitOutTreeMaxLateness
