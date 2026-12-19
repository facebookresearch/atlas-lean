/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceTotalCompletionSatDecPolyManyOneRedUnitOpenShopNoWaitPrecedenceTotalCompletion
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for the SAT reduction to the no-wait open shop with total completion time

The reduction theorem is applied to obtain a polynomial-time map that preserves the decision on
every bit string. A two-machine precedence chain tests machine capacity, job capacity,
precedence, no-wait and the sharp total completion bound; other checks cover malformed and
truncated inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceTotalCompletion

open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan
  (UnitFlowShopPrecedenceMakespanInstance WellFormed)
open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : UnitFlowShopPrecedenceMakespanInstance) :
    unitOpenShopNoWaitPrecedenceTotalCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitOpenShopNoWaitPrecedenceTotalCompletionFeasible i := by
  simp [unitOpenShopNoWaitPrecedenceTotalCompletionDec, bitDecode_bitEncode]

open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan (Prec UnitJobs)

/-- A precedence path starts with an arc out of its first job and ends with an arc into its last
job. -/
private theorem path_ends {n : ℕ} (A : List (ℕ × ℕ)) {a b : Fin n}
    (h : Relation.TransGen (Prec A) a b) :
    (∃ x, ((a : ℕ), x) ∈ A) ∧ ∃ y, (y, (b : ℕ)) ∈ A := by
  induction h with
  | single h => exact ⟨⟨_, h⟩, ⟨_, h⟩⟩
  | tail _ h ih => exact ⟨ih.1, ⟨_, h⟩⟩

/-- Two machines, two unit jobs, arcs `A`, bound `K`. -/
private abbrev two (A : List (ℕ × ℕ)) (K : ℕ) : UnitFlowShopPrecedenceMakespanInstance :=
  (2, [[1, 1], [1, 1]], A, K)

private theorem chain_wellFormed (K : ℕ) : WellFormed (two [(0, 1)] K) := by
  refine ⟨Nat.two_pos, by simp [UnitJobs], by simp, fun j h => ?_⟩
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := path_ends _ h
  simp only [List.mem_singleton, Prod.mk.injEq] at hx hy
  omega

/-- Job `0` fills the slots `0, 1` and job `1` the slots `2, 3`, each without a gap. -/
private theorem chain_sched : IsUnitOpenShopSchedule 2 2 [(0, 1)] (fun k j => 2 * j.1 + k.1) ∧
    ∀ j : Fin 2, ∃ s, ∀ k : Fin 2, s ≤ 2 * j.1 + k.1 ∧ 2 * j.1 + k.1 < s + 2 := by
  refine ⟨?_, fun j => ⟨2 * j.1, fun k => by have := k.isLt; omega⟩⟩
  unfold IsUnitOpenShopSchedule Prec Function.Injective
  decide

/-- Job `0`'s operations occupy two different slots, and job `1` starts after both of them, so
job `1` uses slots `2` or later and ends at `4` or later. -/
private theorem chain_bounds (σ : Fin 2 → Fin 2 → ℕ) (h : IsUnitOpenShopSchedule 2 2 [(0, 1)] σ) :
    3 ≤ max (σ ⟨0, by decide⟩ ⟨1, by decide⟩) (σ ⟨1, by decide⟩ ⟨1, by decide⟩) ∧
      1 ≤ max (σ ⟨0, by decide⟩ ⟨0, by decide⟩) (σ ⟨1, by decide⟩ ⟨0, by decide⟩) := by
  obtain ⟨-, hjob, hp⟩ := h
  have n0 : σ ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ σ ⟨1, by decide⟩ ⟨0, by decide⟩ :=
    fun e => absurd (hjob ⟨0, by decide⟩ e) (by decide)
  have n1 : σ ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ σ ⟨1, by decide⟩ ⟨1, by decide⟩ :=
    fun e => absurd (hjob ⟨1, by decide⟩ e) (by decide)
  have p := fun k k' => hp ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Prec]) k k'
  have p00 := p ⟨0, by decide⟩ ⟨0, by decide⟩
  have p01 := p ⟨0, by decide⟩ ⟨1, by decide⟩
  have p10 := p ⟨1, by decide⟩ ⟨0, by decide⟩
  have p11 := p ⟨1, by decide⟩ ⟨1, by decide⟩
  omega

/-- The jobs complete at `2` and `4`: total `6`. -/
private theorem chain_six : UnitOpenShopNoWaitPrecedenceTotalCompletionFeasible (two [(0, 1)] 6) :=
  ⟨fun k j => 2 * j.1 + k.1, chain_sched.1, chain_sched.2, by decide⟩

/-- The jobs complete at `2` and `4` or later, so the total exceeds `5`. -/
private theorem chain_five :
    ¬ UnitOpenShopNoWaitPrecedenceTotalCompletionFeasible (two [(0, 1)] 5) := by
  rintro ⟨σ, h, -, hK⟩
  have b := chain_bounds σ h
  change ∑ j : Fin 2, Finset.univ.sup (fun k : Fin 2 => σ k j + 1) ≤ 5 at hK
  rw [Fin.sum_univ_two] at hK
  have s : ∀ j : Fin 2, ∀ k : Fin 2, σ k j + 1 ≤ Finset.univ.sup (fun k : Fin 2 => σ k j + 1) :=
    fun j k => Finset.le_sup (f := fun k : Fin 2 => σ k j + 1) (Finset.mem_univ k)
  have s00 := s 0 ⟨0, by decide⟩
  have s01 := s 0 ⟨1, by decide⟩
  have s10 := s 1 ⟨0, by decide⟩
  have s11 := s 1 ⟨1, by decide⟩
  change σ ⟨0, by decide⟩ ⟨0, by decide⟩ + 1 ≤ _ at s00
  change σ ⟨1, by decide⟩ ⟨0, by decide⟩ + 1 ≤ _ at s01
  change σ ⟨0, by decide⟩ ⟨1, by decide⟩ + 1 ≤ _ at s10
  change σ ⟨1, by decide⟩ ⟨1, by decide⟩ + 1 ≤ _ at s11
  omega

/-- The decision problem accepts the encoding of the chain with bound `6`. -/
example : unitOpenShopNoWaitPrecedenceTotalCompletionDec (bitEncode (two [(0, 1)] 6)) = true := by
  simp [unitOpenShopNoWaitPrecedenceTotalCompletionDec, bitDecode_bitEncode, chain_wellFormed,
    chain_six]

/-- It rejects the encoding of the well-formed chain with bound `5`. -/
example : WellFormed (two [(0, 1)] 5) ∧
    unitOpenShopNoWaitPrecedenceTotalCompletionDec (bitEncode (two [(0, 1)] 5)) = false :=
  ⟨chain_wellFormed 5, by
    simp [unitOpenShopNoWaitPrecedenceTotalCompletionDec, bitDecode_bitEncode, chain_five]⟩

/-- Malformed: an operation of length `2`, which the unit-time schedule ignores, so the instance
is feasible. -/
example : UnitOpenShopNoWaitPrecedenceTotalCompletionFeasible ((2, [[1, 2]], [], 2) :
      UnitFlowShopPrecedenceMakespanInstance) ∧
    ¬ WellFormed ((2, [[1, 2]], [], 2) : UnitFlowShopPrecedenceMakespanInstance) := by
  refine ⟨⟨fun k _ => k.1, ?_, fun j => ⟨0, by revert j; decide⟩, by decide⟩,
    fun h => absurd h.2.1 (by simp [UnitJobs])⟩
  unfold IsUnitOpenShopSchedule Prec Function.Injective
  decide

/-- Machine capacity and job capacity alone permit a gap, which the no-wait condition forbids. -/
example : IsUnitOpenShopSchedule 2 2 [] (fun k j => 2 * k.1 + j.1) ∧
    ¬ (∀ j : Fin 2, ∃ s, ∀ k : Fin 2,
      s ≤ 2 * k.1 + j.1 ∧ 2 * k.1 + j.1 < s + 2) := by
  refine ⟨?_, ?_⟩
  · unfold IsUnitOpenShopSchedule Prec Function.Injective
    decide
  · intro h
    obtain ⟨s, hs⟩ := h 0
    have h0 := hs 0
    have h1 := hs 1
    change s ≤ 0 ∧ 0 < s + 2 at h0
    change s ≤ 2 ∧ 2 < s + 2 at h1
    omega

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitOpenShopNoWaitPrecedenceTotalCompletionDec [true] = false := by
  have h : bitDecode (α := UnitFlowShopPrecedenceMakespanInstance) [true] = none := rfl
  simp [unitOpenShopNoWaitPrecedenceTotalCompletionDec, h]

/-- The frozen reduction: SAT many-one reduces in polynomial time to the no-wait open shop. -/
example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec unitOpenShopNoWaitPrecedenceTotalCompletionDec :=
  satDec_polyManyOneRed_unitOpenShopNoWaitPrecedenceTotalCompletion

/-- The reduction yields a polynomial-time map sending SAT yes-instances exactly to accepted
no-wait open-shop instances. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    ∀ x, Cslib.CookLevin.satDec x = true ↔
      unitOpenShopNoWaitPrecedenceTotalCompletionDec (f x) = true := by
  obtain ⟨f, hf, hx⟩ := satDec_polyManyOneRed_unitOpenShopNoWaitPrecedenceTotalCompletion
  exact ⟨f, hf, fun x => by rw [hx x]⟩

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceTotalCompletion
