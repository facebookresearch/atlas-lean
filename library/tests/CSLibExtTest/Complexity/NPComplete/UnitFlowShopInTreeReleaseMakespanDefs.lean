/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitFlowShopInTreeReleaseMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopInTreeReleaseMakespan

open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan
  (Prec PrecWellFormed IsSchedule UnitJobs)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : UnitFlowShopInTreeReleaseMakespanInstance) :
    unitFlowShopInTreeReleaseMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitFlowShopInTreeReleaseMakespanFeasible i := by
  simp [unitFlowShopInTreeReleaseMakespanDec, bitDecode_bitEncode]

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

/-- With arcs `0 → 1` and `0 → 2` on three jobs, both arcs are immediate. -/
private theorem two_succ_imm (b : Fin 3)
    (hm : ((0 : ℕ), (b : ℕ)) ∈ ([(0, 1), (0, 2)] : List (ℕ × ℕ))) :
    Relation.TransGen (Prec [(0, 1), (0, 2)]) ⟨0, by decide⟩ b ∧
      ∀ c, ¬ (Relation.TransGen (Prec [(0, 1), (0, 2)]) ⟨0, by decide⟩ c ∧
        Relation.TransGen (Prec [(0, 1), (0, 2)]) c b) := by
  refine ⟨.single hm, fun c ⟨h1, h2⟩ => ?_⟩
  obtain ⟨-, ⟨y, hy⟩⟩ := path_ends _ h1
  obtain ⟨⟨x, hx⟩, -⟩ := path_ends _ h2
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx hy
  omega

/-- Two machines and one unit job released at `r`, no arcs, makespan bound `K`. -/
private abbrev one (r K : ℕ) : UnitFlowShopInTreeReleaseMakespanInstance :=
  (2, [([1, 1], r)], [], K)

private theorem one_wellFormed (r K : ℕ) : WellFormed (one r K) :=
  ⟨Nat.two_pos, by simp [UnitJobs], ⟨by simp, fun j h => no_path h⟩,
    fun j a b ha _ => (no_path ha.1).elim⟩

/-- The job starts at its release date `1` and ends at `3`. -/
private theorem one_three : UnitFlowShopInTreeReleaseMakespanFeasible (one 1 3) :=
  ⟨fun k _ => 1 + k.1, ⟨by unfold Function.Injective; decide, by decide,
    fun a b h => (no_path (.single h)).elim⟩, by decide, by decide⟩

/-- Released at `2`, the job's second operation cannot end before `4`. -/
private theorem late : ¬ UnitFlowShopInTreeReleaseMakespanFeasible (one 2 3) := by
  rintro ⟨σ, ⟨-, hord, -⟩, hr, hK⟩
  have o := hord ⟨0, by decide⟩ (by decide) ⟨0, by decide⟩
  have r := hr ⟨0, by decide⟩ ⟨0, by decide⟩
  have e := hK ⟨1, by decide⟩ ⟨0, by decide⟩
  change σ ⟨0, by decide⟩ ⟨0, by decide⟩ + 1 ≤ σ ⟨1, by decide⟩ ⟨0, by decide⟩ at o
  change 2 ≤ σ _ _ at r
  change σ _ _ + 1 ≤ 3 at e
  omega

/-- The decision problem accepts the encoding of `one 1 3`. -/
example : unitFlowShopInTreeReleaseMakespanDec (bitEncode (one 1 3)) = true := by
  simp [unitFlowShopInTreeReleaseMakespanDec, bitDecode_bitEncode, one_wellFormed, one_three]

/-- It rejects the encoding of the well-formed instance `one 2 3`. -/
example : WellFormed (one 2 3) ∧
    unitFlowShopInTreeReleaseMakespanDec (bitEncode (one 2 3)) = false :=
  ⟨one_wellFormed 2 3, by simp [unitFlowShopInTreeReleaseMakespanDec, bitDecode_bitEncode, late]⟩

/-- Malformed: an operation of length `2`, which the unit-time schedule ignores, so the instance
is feasible. -/
example : UnitFlowShopInTreeReleaseMakespanFeasible (2, [([1, 2], 0)], [], 2) ∧
    ¬ WellFormed ((2, [([1, 2], 0)], [], 2) : UnitFlowShopInTreeReleaseMakespanInstance) :=
  ⟨⟨fun k _ => k.1, ⟨by unfold Function.Injective; decide, by decide,
    fun a b h => (no_path (.single h)).elim⟩, by decide, by decide⟩,
    fun h => absurd h.2.1 (by simp [UnitJobs])⟩

/-- Malformed: job `0` has the two immediate successors `1` and `2`, which is no in-tree. -/
example : ¬ WellFormed ((2, [([1, 1], 0), ([1, 1], 0), ([1, 1], 0)], [(0, 1), (0, 2)], 9) :
    UnitFlowShopInTreeReleaseMakespanInstance) := by
  rintro ⟨-, -, -, h⟩
  have := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (two_succ_imm _ (by simp))
    (two_succ_imm _ (by simp))
  exact absurd this (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitFlowShopInTreeReleaseMakespanDec [true] = false := by
  have h : bitDecode (α := UnitFlowShopInTreeReleaseMakespanInstance) [true] = none := rfl
  simp [unitFlowShopInTreeReleaseMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopInTreeReleaseMakespan
