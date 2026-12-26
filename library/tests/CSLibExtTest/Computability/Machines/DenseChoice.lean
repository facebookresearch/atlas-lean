/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Machines.DenseChoice
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Boundary examples for dense-choice counter machines -/

open Cslib Cslib.DenseChoice
open scoped NNReal

namespace DenseChoiceTest

private def oneRow {q n : ℕ} (hn : 0 < n) (s t : Fin q) (a : Label n)
    (ha : ∀ i, (a i).guard.Basic) : Machine q n where
  positive := hn
  initial := s
  final := s
  table := {(s, a, t)}
  guards := by simpa using ha

private def transfer : Label 2 := fun i => ⟨.always, if i = 0 then 2 else 3, .dense⟩

private def transferMachine := oneRow (by decide) (0 : Fin 1) 0 transfer (fun _ => trivial)

private noncomputable def pair (x y : ℝ≥0) (i : Fin 2) : ℝ≥0 := if i = 0 then x else y

-- One delta changes both counters, and the final state may have an outgoing transition.
private theorem transferOneThird :
    transferMachine.semantics.Tr transferMachine.semantics.start transfer (0, pair (2/3) 1) := by
  refine ⟨Finset.mem_singleton_self _, 1/3, by norm_num, by norm_num, ?_⟩
  intro i
  refine ⟨trivial, ?_⟩
  fin_cases i <;> norm_num [transfer, pair, Machine.semantics, Action.scale]

-- Separate witnesses 1/3 and 1/2 cannot be combined into a legal firing.
private theorem notIndependentChoices : ¬transfer.Fires (fun _ => 0) (pair (2/3) (3/2)) := by
  rintro ⟨δ, _, _, h⟩
  have h₀ := (h 0).2
  have h₁ := (h 1).2
  norm_num [transfer, pair, Action.scale] at h₀ h₁
  linarith

private def increment : Label 1 := fun _ => ⟨.always, 1, .dense⟩

-- For a single dense increment these strict bounds also prove sufficiency; choices at either
-- endpoint are excluded, not rounded to the nearest available value.
private theorem increment_iff (x y : ℝ≥0) :
    increment.Fires (fun _ => x) (fun _ => y) ↔ (x : ℝ) < y ∧ (y : ℝ) < x + 1 := by
  constructor
  · rintro ⟨δ, h₀, h₁, h⟩
    have he := (h 0).2
    simp [increment, Action.scale] at he
    constructor <;> linarith
  · rintro ⟨h₀, h₁⟩
    refine ⟨y - (x : ℝ), by linarith, by linarith, fun _ => ⟨trivial, ?_⟩⟩
    simp [increment, Action.scale]

private theorem rejectLeftEndpoint : ¬increment.Fires (fun _ => 0) (fun _ => 0) := by
  rw [increment_iff]; norm_num

private theorem rejectRightEndpoint : ¬increment.Fires (fun _ => 0) (fun _ => 1) := by
  rw [increment_iff]; norm_num

private def loop := oneRow (by decide) (0 : Fin 1) 0 increment (fun _ => trivial)

-- The intermediate value fixes the first choice at 1/3; the second is forced to be 1/2.
private theorem freshChoices : loop.semantics.Run [increment, increment] (0, fun _ => 5/6)
    [loop.semantics.start, (0, fun _ => 1/3), (0, fun _ => 5/6)] := by
  apply LTS.Execution.stepL (s := (0, fun _ => 1/3))
  · exact ⟨Finset.mem_singleton_self _, (increment_iff 0 (1/3)).2 (by norm_num)⟩
  apply LTS.Execution.of_tr
  exact ⟨Finset.mem_singleton_self _, (increment_iff (1/3) (5/6)).2 (by norm_num)⟩

private def decrement : Label 1 := fun _ => ⟨.gt 0, -1, .dense⟩

-- Starting at 1/3 one may choose 1/4. Larger choices that would underflow do not rule it out.
private theorem oneLegalDecrement : decrement.Fires (fun _ => 1/3) (fun _ => 1/12) := by
  refine ⟨1/4, by norm_num, by norm_num, fun _ => ?_⟩
  norm_num [decrement, Guard.Holds, Action.scale]

-- With an always-enabled guard, subtracting one from zero still has no nonnegative successor.
private theorem rejectUnitUnderflow (y : Fin 1 → ℝ≥0) :
    ¬Label.Fires (fun _ => ⟨.always, -1, .unit⟩) (fun _ => 0) y := by
  rintro ⟨δ, _, _, h⟩
  have he := (h 0).2
  norm_num [Action.scale] at he
  have nonneg : 0 ≤ (y 0 : ℝ) := (y 0).property
  rw [he] at nonneg
  norm_num at nonneg

-- The zero guard holds before this increment, not after it.
private theorem guardBeforeIncrement :
    Label.Fires (n := 1) (fun _ => ⟨.eq 0, 1, .unit⟩) (fun _ => 0) (fun _ => 1) := by
  refine ⟨1/2, by norm_num, by norm_num, fun _ => ?_⟩
  norm_num [Guard.Holds, Action.scale]

private theorem extraZeroTest : (Guard.lt 0).Testable 0 ∧ ¬(Guard.lt 0).Basic ∧
    ∀ x, ¬(Guard.lt 0).Holds x :=
  ⟨Nat.zero_le _, id, fun _ => by simp [Guard.Holds]⟩

private def idleUnit : Label 1 := fun _ => ⟨.always, 0, .unit⟩

private def branch := oneRow (by decide) (0 : Fin 2) 1 idleUnit (fun _ => trivial)

-- A zero coefficient is a numerical no-op but cannot disguise a syntactic unit action as dense.
private theorem unitTagAtZeroFactor : ¬branch.PurelyDenseCounter 0 := by
  intro h
  have bad := h (0, idleUnit, 1) (Finset.mem_singleton_self _)
  contradiction

private theorem branchStep : branch.semantics.Tr branch.semantics.start idleUnit
    (1, fun _ => 0) := by
  refine ⟨Finset.mem_singleton_self _, 1/2, by norm_num, by norm_num, fun _ => ?_⟩
  norm_num [idleUnit, Guard.Holds, Action.scale, Machine.semantics]

-- The initial state is final, so the empty (not necessarily maximal) run accepts.
private theorem acceptsWithoutMoving : branch.semantics.Visits 0 :=
  ⟨[], _, _, .refl _, rfl, _, List.mem_cons_self, rfl⟩

-- The reachable nonfinal sink cannot occur on an accepting run, at *any* middle valuation.
private theorem sinkReachableButNotVisited :
    branch.semantics.toLTS.CanReach branch.semantics.start (1, fun _ => 0) ∧
    ¬branch.semantics.Visits 1 := by
  refine ⟨⟨_, LTS.MTr.single _ branchStep⟩, ?_⟩
  rintro hv
  obtain ⟨x, y, _, labels, path⟩ := (branch.semantics.visits_iff 1).mp hv
  have distinct : (1 : Fin 2) ≠ 0 := by decide
  cases labels with
  | nil => exact distinct (congrArg Prod.fst (path.nil_eq _))
  | cons a as =>
    obtain ⟨_, st, _⟩ := LTS.MTr.cons_iff.mp path
    exact distinct (congrArg Prod.fst (Finset.mem_singleton.mp st.1))

private def leaveLabel : Label 1 := fun _ => ⟨.always, 1, .unit⟩

private def leave := oneRow (by decide) (0 : Fin 2) 1 leaveLabel (fun _ => trivial)

-- A nonaccepting endpoint already disproves a proposed value bound.
private theorem boundIncludesRejectingBranch : ¬leave.semantics.BoundedBy 0 0 := by
  intro hb
  have st : leave.semantics.Tr leave.semantics.start leaveLabel (1, fun _ => 1) := by
    refine ⟨Finset.mem_singleton_self _, 1/2, by norm_num, by norm_num, fun _ => ?_⟩
    norm_num [leaveLabel, Guard.Holds, Action.scale, Machine.semantics]
  have bad := hb _ ⟨_, LTS.MTr.single _ st⟩
  exact absurd bad (not_le_of_gt zero_lt_one)

-- A k-testable threshold can be attained exactly; a larger threshold is outside the alphabet.
private theorem thresholdBoundary : (Guard.eq 2).Testable 2 ∧ (Guard.eq 2).Holds 2 ∧
    ¬(Guard.gt 2).Holds 2 ∧ ¬(Guard.lt 3).Testable 2 := by
  norm_num [Guard.Testable, Guard.Holds]

private def twoTest : Machine 1 1 (Guard.Testable 2) where
  positive := by decide
  initial := 0
  final := 0
  table := {(0, fun _ => ⟨.eq 2, 0, .unit⟩, 0)}
  guards := fun _ hr _ => by
    rw [Finset.mem_singleton.mp hr]
    exact Nat.le_refl 2

-- The table-level classifier reads the rows: the `eq 2` row is 2-testable but not 1-testable.
private theorem twoTestableNotOne : twoTest.TestableCounter 2 0 ∧ ¬twoTest.TestableCounter 1 0 :=
  ⟨twoTest.testable_of_guard_alphabet 0, fun h => by
    have bad : 2 ≤ 1 := h _ (Finset.mem_singleton_self _)
    omega⟩

-- A downstream use of the unit-step invariant needs no choices of instances or universes.
private theorem discreteCounterFromZero {q n : ℕ} (M : Machine q n) (i : Fin n)
    (unit : M.DiscreteCounter i) {c : Config q n}
    (h : M.semantics.toLTS.CanReach M.semantics.start c) : ∃ z : ℤ, (c.2 i : ℝ) = z := by
  obtain ⟨trace, run⟩ := h
  exact M.integral_of_discrete i unit _ trace _ run ⟨0, by simp [Machine.semantics]⟩

end DenseChoiceTest
