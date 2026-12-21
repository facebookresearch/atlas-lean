/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelaysDefs
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelays

open MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling (OpenShopSchedulingInstance)
open MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling
  (IsOpenShopSchedule taskLength)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two machines, one job of two unit tasks, the bound `K`, and the delay matrix `t`. -/
private abbrev oneJob (K : ℕ) (t : List (List ℕ)) :
    UnitOpenShopSymmetricTransportationDelaysInstance :=
  ((2, [[1, 1]], K), t)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : UnitOpenShopSymmetricTransportationDelaysInstance) :
    unitOpenShopSymmetricTransportationDelaysDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitOpenShopSymmetricTransportationDelaysFeasible i := by
  simp [unitOpenShopSymmetricTransportationDelaysDec, bitDecode_bitEncode]

/-- A missing delay reads as `0` (`List.getD`). -/
example : delay (oneJob 3 [[0]]) 0 1 = 0 ∧ delay (oneJob 3 [[0]]) 1 0 = 0 := ⟨rfl, rfl⟩

/-- The delay `1` between the two machines, in both directions, is well formed. -/
private theorem oneJob_wellFormed (K : ℕ) (hK : K = 3 ∨ K = 2) :
    WellFormed (oneJob K [[0, 1], [1, 0]]) := by
  rcases hK with rfl | rfl <;>
  · exact ⟨by unfold NoWaitFlowShopScheduling.WellFormed; decide, by decide, by decide,
      by decide, by decide, by decide⟩

/-- The unit tasks of the job, at start times at least `1` apart, occupy disjoint intervals. -/
private theorem disjoint_tasks (K : ℕ) (t : List (List ℕ)) (s : Fin 2 → ℕ)
    (h : ∀ p q : Fin 2, p ≠ q → s p + 1 ≤ s q ∨ s q + 1 ≤ s p) :
    ∀ j p q, p ≠ q → Disjoint (Set.Ico (s p) (s p + taskLength (oneJob K t).1 p j))
      (Set.Ico (s q) (s q + taskLength (oneJob K t).1 q j)) := by
  intro j p q hpq
  have hl : ∀ p, taskLength (oneJob K t).1 p j = 1 := fun p => by
    fin_cases j; fin_cases p <;> rfl
  rw [hl, hl, Set.Ico_disjoint_Ico]
  rcases h p q hpq with h | h <;> omega

/-- Task on machine `0` at `0`, then on machine `1` at `2` after the delay `1`: done by `3`. -/
private theorem oneJob_three_feasible :
    UnitOpenShopSymmetricTransportationDelaysFeasible (oneJob 3 [[0, 1], [1, 0]]) :=
  ⟨fun p _ => 2 * p.1, ⟨by decide, by decide,
    disjoint_tasks 3 _ (fun p => 2 * p.1) (by decide), by decide⟩, by decide⟩

/-- The delay keeps the later task at `2` or later, so it ends after the bound `2`. -/
private theorem oneJob_two_infeasible :
    ¬ UnitOpenShopSymmetricTransportationDelaysFeasible (oneJob 2 [[0, 1], [1, 0]]) := by
  rintro ⟨σ, ⟨-, -, -, hK⟩, hdel⟩
  have a := hK 0 0
  have b := hK 1 0
  change σ 0 0 + 1 ≤ 2 at a
  change σ 1 0 + 1 ≤ 2 at b
  rcases le_total (σ 0 0) (σ 1 0) with h | h
  · have := hdel 0 0 1 (by decide) h
    change σ 0 0 + 1 + 1 ≤ σ 1 0 at this
    omega
  · have := hdel 0 1 0 (by decide) h
    change σ 1 0 + 1 + 1 ≤ σ 0 0 at this
    omega

/-- The decision problem accepts the encoding of the job with bound `3`. -/
example : unitOpenShopSymmetricTransportationDelaysDec
    (bitEncode (oneJob 3 [[0, 1], [1, 0]])) = true := by
  simp [unitOpenShopSymmetricTransportationDelaysDec, bitDecode_bitEncode,
    oneJob_wellFormed 3 (.inl rfl), oneJob_three_feasible]

/-- It rejects the encoding of the well-formed instance with bound `2`. -/
example : WellFormed (oneJob 2 [[0, 1], [1, 0]]) ∧
    unitOpenShopSymmetricTransportationDelaysDec (bitEncode (oneJob 2 [[0, 1], [1, 0]])) =
      false :=
  ⟨oneJob_wellFormed 2 (.inr rfl), by
    simp [unitOpenShopSymmetricTransportationDelaysDec, bitDecode_bitEncode,
      oneJob_two_infeasible]⟩

/-- Malformed but feasible: an asymmetric matrix with no delay from machine `1` to machine `0`
lets the job run on machine `1` at `0` and machine `0` at `1`, done by `2`; the decision problem
rejects the instance only through `WellFormed`. -/
example : UnitOpenShopSymmetricTransportationDelaysFeasible (oneJob 2 [[0, 1], [0, 0]]) ∧
    unitOpenShopSymmetricTransportationDelaysDec (bitEncode (oneJob 2 [[0, 1], [0, 0]])) =
      false := by
  have hw : ¬ WellFormed (oneJob 2 [[0, 1], [0, 0]]) :=
    fun h => absurd (h.2.2.2.2.1 0 1) (by decide)
  refine ⟨⟨fun p _ => 1 - p.1, ⟨by decide, by decide,
    disjoint_tasks 2 _ (fun p => 1 - p.1) (by decide), by decide⟩, by decide⟩, ?_⟩
  simp [unitOpenShopSymmetricTransportationDelaysDec, bitDecode_bitEncode, hw]

/-- Malformed: a nonzero diagonal entry, a missing row, or a task of length `2`. -/
example : ¬ WellFormed (oneJob 3 [[1, 1], [1, 0]]) ∧ ¬ WellFormed (oneJob 3 [[0, 1]]) ∧
    ¬ WellFormed (((2, [[2, 1]], 3), [[0, 1], [1, 0]]) :
      UnitOpenShopSymmetricTransportationDelaysInstance) :=
  ⟨fun h => absurd (h.2.2.2.2.2 0) (by decide), fun h => absurd h.2.2.1 (by decide),
    fun h => absurd (h.2.1 [2, 1] (by decide) 2 (by decide)) (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitOpenShopSymmetricTransportationDelaysDec [true] = false := by
  have h : bitDecode (α := UnitOpenShopSymmetricTransportationDelaysInstance) [true] = none := rfl
  simp [unitOpenShopSymmetricTransportationDelaysDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelays
