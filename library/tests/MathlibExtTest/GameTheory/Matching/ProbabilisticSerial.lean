/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.ProbabilisticSerial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the probabilistic serial mechanism with quotas

* For any supplies and preferences: the eating algorithm reaches time `1` after `|N|` steps, every
  agent eats one unit, and the outcome is a random assignment.
* One agent and two object types with one copy each: the agent eats his favorite type entirely, in
  one step.
* Two agents with the same preference and two types with one copy each: in the first step both eat
  the preferred type, which runs out at time `1/2`; in the second both eat the other type, until
  time `1`. Each agent gets half of each type.
* Two types running out at once: four agents and three types with one, one and two copies. Two
  agents prefer type `0` and two prefer type `1`; both types run out at time `1/2`, in the same
  step, and then all four agents eat type `2` until time `1`, after which the steps change nothing.
-/

namespace MathlibExtTest.GameTheory.Matching.ProbabilisticSerial

open Finset MathlibExt.Order MathlibExt.GameTheory.Matching.RandomAssignment
open MathlibExt.GameTheory.Matching.ProbabilisticSerial

/-! ## The general properties -/

example {N A : Type*} [Fintype N] [Fintype A] [Nonempty N] (S : Supply N A)
    (pr : N → StrictTotalOrder A) :
    (eatingState S pr (Fintype.card N)).1 = 1 ∧ (∀ i, ∑ a, probabilisticSerial S pr i a = 1) ∧
      IsRandomAssignment S (probabilisticSerial S pr) :=
  ⟨((eatingState_card_and_isMechanism_probabilisticSerial S).1 pr inferInstance).1,
    (eatingState_card_and_isMechanism_probabilisticSerial S).2.1 pr,
    (eatingState_card_and_isMechanism_probabilisticSerial S).2.2 pr⟩

/-! ## Two types, one copy each -/

/-- One copy of each of two types, for one or two agents. -/
def unitSupply (N : Type*) [Fintype N] (h : Fintype.card N ≤ 2) : Supply N (Fin 2) where
  quota _ := 1
  quota_pos _ := Nat.one_pos
  card_le_sum := by simpa using h

/-- The preference that ranks type `0` above type `1`. -/
def pref0 : StrictTotalOrder (Fin 2) where
  lt b a := b = 0 ∧ a = 1
  irrefl a h := by rw [h.1] at h; exact absurd h.2 (by decide)
  trans h h' := ⟨h.1, h'.2⟩
  total {a b} h := by fin_cases a <;> fin_cases b <;> simp_all

-- With nothing exhausted, type `0` is the favorite of `pref0`.
theorem isFavorite_pref0_univ (a : Fin 2) : IsFavorite pref0 univ a ↔ a = 0 := by
  fin_cases a <;> simp [IsFavorite, pref0, Fin.forall_fin_two]

-- With type `0` exhausted, type `1` is the favorite of `pref0`.
theorem isFavorite_pref0_one (a : Fin 2) : IsFavorite pref0 {1} a ↔ a = 1 := by
  fin_cases a <;> simp [IsFavorite, pref0]

/-! ### One agent -/

/-- One copy of each of the two types, for one agent. -/
def S1 : Supply Unit (Fin 2) := unitSupply Unit (by simp)

/-- One agent who prefers type `0`. -/
def pr1 : Unit → StrictTotalOrder (Fin 2) := fun _ => pref0

theorem remaining_S1_zero : remaining S1 (0 : Unit → Fin 2 → ℝ) = univ := by
  ext a
  simp [remaining, S1, unitSupply]

theorem eaters_pr1_univ (a : Fin 2) : eaters pr1 univ a = if a = 0 then 1 else 0 := by
  classical
  unfold eaters
  fin_cases a <;> simp [pr1, isFavorite_pref0_univ]

theorem gaps_S1_zero : gaps S1 pr1 (0 : Unit → Fin 2 → ℝ) = {1} := by
  classical
  unfold gaps
  simp only [remaining_S1_zero]
  ext y
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_singleton, eaters_pr1_univ]
  constructor
  · rintro ⟨a, ha, rfl⟩
    fin_cases a
    · simp [S1, unitSupply]
    · simp at ha
  · rintro rfl
    exact ⟨0, by simp, by simp [S1, unitSupply]⟩

theorem stepLength_S1_zero : stepLength S1 pr1 0 (0 : Unit → Fin 2 → ℝ) = 1 := by
  unfold stepLength
  simp only [gaps_S1_zero, sub_zero, insert_eq_of_mem (mem_singleton_self (1 : ℝ)),
    min'_singleton]

-- The agent eats type `0` entirely, and the algorithm ends after its one step.
example : probabilisticSerial S1 pr1 () 0 = 1 ∧ probabilisticSerial S1 pr1 () 1 = 0 := by
  have h1 : probabilisticSerial S1 pr1 = (eatingStep S1 pr1 (0, 0)).2 := rfl
  rw [h1]
  simp only [eatingStep, remaining_S1_zero, stepLength_S1_zero, pr1, isFavorite_pref0_univ]
  norm_num

/-! ### Two agents with the same preference -/

/-- One copy of each of the two types, for two agents. -/
def S2 : Supply (Fin 2) (Fin 2) := unitSupply (Fin 2) (by simp)

/-- Two agents who prefer type `0`. -/
def pr2 : Fin 2 → StrictTotalOrder (Fin 2) := fun _ => pref0

/-- The amounts eaten after the first step: half of type `0` each. -/
noncomputable def P1 : Fin 2 → Fin 2 → ℝ := fun _ a => if a = 0 then 1 / 2 else 0

theorem remaining_S2_zero : remaining S2 (0 : Fin 2 → Fin 2 → ℝ) = univ := by
  ext a
  simp [remaining, S2, unitSupply]

theorem eaters_pr2_univ (a : Fin 2) : eaters pr2 univ a = if a = 0 then 2 else 0 := by
  classical
  unfold eaters
  fin_cases a <;> simp [pr2, isFavorite_pref0_univ]

theorem gaps_S2_zero : gaps S2 pr2 (0 : Fin 2 → Fin 2 → ℝ) = {1 / 2} := by
  classical
  unfold gaps
  simp only [remaining_S2_zero]
  ext y
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_singleton, eaters_pr2_univ]
  constructor
  · rintro ⟨a, ha, rfl⟩
    fin_cases a
    · simp [S2, unitSupply]
    · simp at ha
  · rintro rfl
    exact ⟨0, by simp, by simp [S2, unitSupply]⟩

theorem stepLength_S2_zero : stepLength S2 pr2 0 (0 : Fin 2 → Fin 2 → ℝ) = 1 / 2 := by
  unfold stepLength
  simp only [gaps_S2_zero, sub_zero]
  norm_num

-- In the first step both agents eat type `0`, which runs out at time `1/2`.
theorem eatingStep_S2_zero : eatingStep S2 pr2 (0, 0) = (1 / 2, P1) := by
  refine Prod.ext ?_ ?_
  · simp only [eatingStep, stepLength_S2_zero, zero_add]
  · funext i a
    simp only [eatingStep, remaining_S2_zero, stepLength_S2_zero, pr2, isFavorite_pref0_univ,
      Pi.zero_apply, zero_add, P1]

theorem remaining_S2_P1 : remaining S2 P1 = {1} := by
  ext a
  fin_cases a <;> simp [remaining, S2, unitSupply, P1]

theorem eaters_pr2_one (a : Fin 2) : eaters pr2 {1} a = if a = 1 then 2 else 0 := by
  classical
  unfold eaters
  fin_cases a <;> simp [pr2, isFavorite_pref0_one]

theorem gaps_S2_P1 : gaps S2 pr2 P1 = {1 / 2} := by
  classical
  unfold gaps
  simp only [remaining_S2_P1]
  ext y
  simp only [mem_image, mem_filter, mem_singleton, eaters_pr2_one]
  constructor
  · rintro ⟨a, ⟨rfl, -⟩, rfl⟩
    simp [S2, unitSupply, P1]
  · rintro rfl
    exact ⟨1, ⟨rfl, by simp⟩, by simp [S2, unitSupply, P1]⟩

theorem stepLength_S2_P1 : stepLength S2 pr2 (1 / 2) P1 = 1 / 2 := by
  unfold stepLength
  simp only [gaps_S2_P1]
  norm_num

-- In the second step both agents eat type `1` until time `1`: each gets half of each type.
example (i a : Fin 2) : probabilisticSerial S2 pr2 i a = 1 / 2 := by
  have h : probabilisticSerial S2 pr2 = (eatingStep S2 pr2 (eatingStep S2 pr2 (0, 0))).2 := rfl
  rw [h, eatingStep_S2_zero]
  simp only [eatingStep, remaining_S2_P1, stepLength_S2_P1, pr2, isFavorite_pref0_one, P1]
  fin_cases a <;> norm_num

/-! ## Two types running out at once -/

/-- The strict order of `Fin 3` given by the ranks `r`, an injective map to `ℕ`. -/
def rankOrder (r : Fin 3 → ℕ) (hr : Function.Injective r) : StrictTotalOrder (Fin 3) where
  lt a b := r a < r b
  irrefl _ := lt_irrefl _
  trans h h' := lt_trans h h'
  total {a b} h := by
    rcases lt_trichotomy (r a) (r b) with h1 | h1 | h1
    · exact Or.inl h1
    · exact absurd (hr h1) h
    · exact Or.inr h1

/-- The preference `0 ≻ 1 ≻ 2`. -/
def prefA : StrictTotalOrder (Fin 3) :=
  rankOrder ![0, 1, 2] (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)

/-- The preference `1 ≻ 0 ≻ 2`. -/
def prefB : StrictTotalOrder (Fin 3) :=
  rankOrder ![1, 0, 2] (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)

/-- One, one and two copies of the three types, for four agents. -/
def S4 : Supply (Fin 4) (Fin 3) where
  quota := ![1, 1, 2]
  quota_pos a := by fin_cases a <;> simp
  card_le_sum := by simp [Fin.sum_univ_three]

/-- Agents `0` and `1` have the preference `0 ≻ 1 ≻ 2`, agents `2` and `3` the preference
`1 ≻ 0 ≻ 2`. -/
def pr4 : Fin 4 → StrictTotalOrder (Fin 3) := fun i => if (i : ℕ) < 2 then prefA else prefB

/-- The favorite type of each agent with nothing exhausted. -/
def top4 (i : Fin 4) : Fin 3 := if (i : ℕ) < 2 then 0 else 1

theorem isFavorite_pr4_univ (i : Fin 4) (a : Fin 3) : IsFavorite (pr4 i) univ a ↔ a = top4 i := by
  unfold pr4 top4
  split_ifs <;> fin_cases a <;>
    simp [IsFavorite, prefA, prefB, rankOrder, Fin.forall_fin_succ]

theorem isFavorite_two (r : StrictTotalOrder (Fin 3)) (a : Fin 3) :
    IsFavorite r {2} a ↔ a = 2 := by
  constructor
  · exact fun h => mem_singleton.mp h.1
  · rintro rfl
    exact ⟨mem_singleton_self _, fun b hb hb2 => absurd (mem_singleton.mp hb) hb2⟩

/-- The amounts eaten after the first step: half of his favorite type for each agent. -/
noncomputable def Q1 : Fin 4 → Fin 3 → ℝ := fun i a => if a = top4 i then 1 / 2 else 0

/-- The amounts eaten after the second step: half of type `2` more for each agent. -/
noncomputable def Q2 : Fin 4 → Fin 3 → ℝ := fun i a => Q1 i a + if a = 2 then 1 / 2 else 0

theorem remaining_S4_zero : remaining S4 (0 : Fin 4 → Fin 3 → ℝ) = univ := by
  ext a
  fin_cases a <;> simp [remaining, S4]

theorem eaters_pr4_univ (a : Fin 3) : eaters pr4 univ a = if a = 2 then 0 else 2 := by
  classical
  unfold eaters
  simp only [isFavorite_pr4_univ]
  fin_cases a <;> decide

theorem gaps_S4_zero : gaps S4 pr4 (0 : Fin 4 → Fin 3 → ℝ) = {1 / 2} := by
  classical
  unfold gaps
  simp only [remaining_S4_zero]
  ext y
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_singleton, eaters_pr4_univ]
  constructor
  · rintro ⟨a, ha, rfl⟩
    fin_cases a
    · norm_num [S4]
    · norm_num [S4]
    · simp at ha
  · rintro rfl
    exact ⟨0, by simp, by norm_num [S4]⟩

theorem stepLength_S4_zero : stepLength S4 pr4 0 (0 : Fin 4 → Fin 3 → ℝ) = 1 / 2 := by
  unfold stepLength
  simp only [gaps_S4_zero, sub_zero]
  norm_num

-- In the first step each agent eats half of his favorite type.
theorem eatingStep_S4_zero : eatingStep S4 pr4 (0, 0) = (1 / 2, Q1) := by
  refine Prod.ext ?_ ?_
  · simp only [eatingStep, stepLength_S4_zero, zero_add]
  · funext i a
    simp only [eatingStep, remaining_S4_zero, stepLength_S4_zero, isFavorite_pr4_univ,
      Pi.zero_apply, zero_add, Q1]

-- Types `0` and `1` both run out at time `1/2`, in the first step.
theorem remaining_S4_Q1 : remaining S4 Q1 = {2} := by
  ext a
  fin_cases a <;> norm_num [remaining, S4, Q1, top4, Fin.sum_univ_four]

theorem eaters_pr4_two (a : Fin 3) : eaters pr4 {2} a = if a = 2 then 4 else 0 := by
  classical
  unfold eaters
  simp only [isFavorite_two]
  fin_cases a <;> decide

theorem gaps_S4_Q1 : gaps S4 pr4 Q1 = {1 / 2} := by
  classical
  unfold gaps
  simp only [remaining_S4_Q1]
  ext y
  simp only [mem_image, mem_filter, mem_singleton, eaters_pr4_two]
  constructor
  · rintro ⟨a, ⟨rfl, -⟩, rfl⟩
    norm_num [S4, Q1, top4, Fin.sum_univ_four]
  · rintro rfl
    exact ⟨2, ⟨rfl, by simp⟩, by norm_num [S4, Q1, top4, Fin.sum_univ_four]⟩

theorem stepLength_S4_Q1 : stepLength S4 pr4 (1 / 2) Q1 = 1 / 2 := by
  unfold stepLength
  simp only [gaps_S4_Q1]
  norm_num

-- In the second step all four agents eat type `2`, until time `1`.
theorem eatingStep_S4_Q1 : eatingStep S4 pr4 (1 / 2, Q1) = (1, Q2) := by
  refine Prod.ext ?_ ?_
  · simp only [eatingStep, stepLength_S4_Q1]
    norm_num
  · funext i a
    simp only [eatingStep, remaining_S4_Q1, stepLength_S4_Q1, isFavorite_two, Q2]

theorem remaining_S4_Q2 : remaining S4 Q2 = ∅ := by
  ext a
  fin_cases a <;> norm_num [remaining, S4, Q2, Q1, top4, Fin.sum_univ_four]

-- At time `1` every type has run out, and a step changes nothing.
theorem eatingStep_S4_Q2 : eatingStep S4 pr4 (1, Q2) = (1, Q2) := by
  have hl : stepLength S4 pr4 1 Q2 = 0 := by
    unfold stepLength gaps
    simp [remaining_S4_Q2]
  refine Prod.ext ?_ ?_
  · simp only [eatingStep, hl, add_zero]
  · funext i a
    simp [eatingStep, hl]

-- Agents `0` and `1` get half of type `0` and half of type `2`; agents `2` and `3` half of
-- type `1` and half of type `2`.
example : probabilisticSerial S4 pr4 = Q2 := by
  have h : probabilisticSerial S4 pr4 =
      (eatingStep S4 pr4 (eatingStep S4 pr4 (eatingStep S4 pr4 (eatingStep S4 pr4 (0, 0))))).2 :=
    rfl
  rw [h, eatingStep_S4_zero, eatingStep_S4_Q1, eatingStep_S4_Q2, eatingStep_S4_Q2]

example : Q2 0 = ![1 / 2, 0, 1 / 2] ∧ Q2 3 = ![0, 1 / 2, 1 / 2] := by
  refine ⟨funext fun a => ?_, funext fun a => ?_⟩ <;> fin_cases a <;> norm_num [Q2, Q1, top4]

end MathlibExtTest.GameTheory.Matching.ProbabilisticSerial
