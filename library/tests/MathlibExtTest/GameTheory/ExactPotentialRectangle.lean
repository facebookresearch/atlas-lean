/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Data.Fin.VecNotation
import MathlibExt.GameTheory.ExactPotentialRectangle

/-! # Tests for the four-corner criterion for exact potential games

* the criterion in the form with finitely many players and finite nonempty action sets;
* a two-player `3 × 3` game, given only by its cost tables, whose rectangles all vanish, so it has
  an exact potential and hence a pure Nash equilibrium;
* every congestion game satisfies the criterion (via Rosenthal's theorem);
* boundary cases: one player, and an empty action set;
* matching pennies in cost form has a rectangle sum `4` and no exact potential;
* a false strengthening: vanishing of the rectangles through a single base profile does not give
  an exact potential, as a three-player game shows.
-/

namespace MathlibExtTest.GameTheory.ExactPotentialRectangle

open MathlibExt.GameTheory.PotentialGame Function

/-- The finite-action specialization of Corollary 2.9. The source needs only finitely many
players, not finitely many actions. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
    [∀ i, Nonempty (S i)] (cost : ι → (∀ i, S i) → ℝ) :
    (∃ Φ, IsExactPotential cost Φ) ↔ RectangleCondition cost :=
  exists_isExactPotential_iff_rectangleCondition

/-- The rectangle sum of integer costs, computed in `ℤ`. -/
def rectangleSumInt {ι : Type} [DecidableEq ι] {S : ι → Type} (c : ι → (∀ i, S i) → ℤ)
    (s : ∀ i, S i) (i j : ι) (a : S i) (b : S j) : ℤ :=
  (c i (update s i a) - c i s) +
    (c j (update (update s i a) j b) - c j (update s i a)) +
    (c i (update s j b) - c i (update (update s i a) j b)) +
    (c j s - c j (update s j b))

theorem rectangleSum_intCast {ι : Type} [DecidableEq ι] {S : ι → Type}
    (c : ι → (∀ i, S i) → ℤ) (s : ∀ i, S i) (i j : ι) (a : S i) (b : S j) :
    rectangleSum (fun i s => (c i s : ℝ)) s i j a b = (rectangleSumInt c s i j a b : ℝ) := by
  simp only [rectangleSum, rectangleSumInt]
  push_cast
  ring

theorem rectangleCondition_of_int {ι : Type} [DecidableEq ι] {S : ι → Type}
    {c : ι → (∀ i, S i) → ℤ}
    (h : ∀ (s : ∀ i, S i) (i j : ι), i ≠ j → ∀ (a : S i) (b : S j),
      rectangleSumInt c s i j a b = 0) :
    RectangleCondition (fun i s => (c i s : ℝ)) := fun s i j hij a b => by
  rw [rectangleSum_intCast, h s i j hij a b, Int.cast_zero]

/-! ## A `3 × 3` game with an exact potential -/

/-- Row's and column's costs in a two-player game with three actions each. The tables are not
equal, neither player's cost ignores its own action, and no potential is supplied. -/
def costA : Fin 2 → (Fin 2 → Fin 3) → ℤ := fun i s =>
  if i = 0 then ![![1, -1, 7], ![2, 1, 5], ![7, -3, 4]] (s 0) (s 1)
  else ![![4, 6, 9], ![1, 4, 3], ![5, -1, 1]] (s 0) (s 1)

theorem costA_rectangleSumInt : ∀ (s : Fin 2 → Fin 3) (i j : Fin 2), i ≠ j →
    ∀ (a b : Fin 3), rectangleSumInt costA s i j a b = 0 := by
  decide +kernel

theorem costA_exists_isExactPotential :
    ∃ Φ, IsExactPotential (fun i s => (costA i s : ℝ)) Φ :=
  exists_isExactPotential_of_rectangleCondition (rectangleCondition_of_int costA_rectangleSumInt)

/-- Combined with Monderer–Shapley Corollary 2.2, the criterion yields a pure Nash equilibrium. -/
example : ∃ s, IsPureNash (fun i s => (costA i s : ℝ)) s := by
  obtain ⟨Φ, hΦ⟩ := costA_exists_isExactPotential
  exact hΦ.exists_isPureNash

/-- On the infinite action space `ℤ`, common squared-distance costs pass the rectangle test;
no finite-action instance is needed by the criterion. -/
example : let cost : Fin 2 → (Fin 2 → ℤ) → ℝ := fun _ s => ((s 0 - s 1 : ℤ) : ℝ) ^ 2
    ∃ Φ, IsExactPotential cost Φ := by
  intro cost
  apply exists_isExactPotential_of_rectangleCondition
  intro s i j hij a b
  simp only [rectangleSum, cost]
  ring

/-- The two players' tables really differ. -/
example : costA 0 ≠ costA 1 := fun h => by
  have := congrFun h (fun _ => 0)
  revert this
  decide +kernel

/-! ## Congestion games and boundary cases -/

/-- Every congestion game satisfies the criterion, by Rosenthal's theorem. -/
example {ι R : Type*} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]
    {S : ι → Type*} (G : CongestionGame ι R S) : RectangleCondition G.cost :=
  G.isExactPotential_potential.rectangleCondition

/-- With a single player the criterion is vacuous, so every one-player game has an exact
potential. -/
example (c : Unit → (Unit → Fin 3) → ℝ) : ∃ Φ, IsExactPotential c Φ :=
  exists_isExactPotential_of_rectangleCondition fun _ i j hij => absurd (Subsingleton.elim i j) hij

/-- An empty action set: there are no profiles, and the iff still holds. -/
example (c : Fin 2 → (Fin 2 → Empty) → ℝ) :
    (∃ Φ, IsExactPotential c Φ) ↔ RectangleCondition c :=
  exists_isExactPotential_iff_rectangleCondition

/-- Orientation: reversing a rectangle negates its sum. -/
example (c : Fin 2 → (Fin 2 → Fin 3) → ℝ) (s : Fin 2 → Fin 3) (a b : Fin 3) :
    rectangleSum c s 1 0 b a = -rectangleSum c s 0 1 a b :=
  rectangleSum_swap c s (by decide) a b

/-! ## Matching pennies has no exact potential -/

/-- Matching pennies in cost form: row pays `1` on a mismatch, column pays `1` on a match. -/
def costMP : Fin 2 → (Fin 2 → Fin 2) → ℤ := fun i s =>
  if i = 0 then (if s 0 = s 1 then 0 else 1) else (if s 0 = s 1 then 1 else 0)

theorem costMP_rectangleSumInt : rectangleSumInt costMP (fun _ => 0) 0 1 1 1 = 4 := by
  decide +kernel

theorem costMP_not_exists_isExactPotential :
    ¬ ∃ Φ, IsExactPotential (fun i s => (costMP i s : ℝ)) Φ := by
  rintro ⟨Φ, hΦ⟩
  have h := hΦ.rectangleSum_eq_zero (fun _ => 0) (i := 0) (j := 1) (by decide) 1 1
  rw [rectangleSum_intCast, costMP_rectangleSumInt] at h
  norm_num at h

/-- Matching pennies as a strategic game with payoffs the negated costs. -/
noncomputable def gameMP : MathlibExt.GameTheory.StrategicGame (Fin 2) (fun _ => Fin 2) where
  payoff i s := -(costMP i s : ℝ)
  strategy_nonempty _ := ⟨0⟩

/-- Through the path API: the genuine rectangle path from `(0, 0)` has payoff integral `-4`. -/
example : (rectanglePath (fun _ => (0 : Fin 2)) (i := (0 : Fin 2)) (j := 1) (by decide) 1 1
    (by decide) (by decide)).pathIntegral gameMP = -4 := by
  have h := neg_pathIntegral_rectanglePath (cost := fun i s => (costMP i s : ℝ)) gameMP
    (fun _ _ => rfl) (fun _ => (0 : Fin 2)) (i := (0 : Fin 2)) (j := 1) (by decide) 1 1
    (by decide) (by decide)
  rw [rectangleSum_intCast, costMP_rectangleSumInt] at h
  push_cast at h
  linarith

/-- The `3 × 3` game satisfies the path form of the criterion. -/
example (G : MathlibExt.GameTheory.StrategicGame (Fin 2) (fun _ => Fin 3))
    (hG : ∀ i s, G.payoff i s = -(costA i s : ℝ)) (s : Fin 2 → Fin 3) (a b : Fin 3)
    (ha : a ≠ s 0) (hb : b ≠ s 1) :
    (rectanglePath s (i := (0 : Fin 2)) (j := 1) (by decide) a b ha hb).pathIntegral G = 0 :=
  (rectangleCondition_iff_pathIntegral G hG).1
    (rectangleCondition_of_int costA_rectangleSumInt) s 0 1 (by decide) a b ha hb

/-! ## False strengthening: rectangles through one base profile are not enough -/

/-- Player `0` pays `1` exactly when all three players choose `1`; the others pay nothing. -/
def costB : Fin 3 → (Fin 3 → Fin 2) → ℤ := fun i s =>
  if i = 0 ∧ s 0 = 1 ∧ s 1 = 1 ∧ s 2 = 1 then 1 else 0

/-- Every rectangle through the all-zero profile vanishes. -/
theorem costB_base_rectangleSumInt : ∀ (i j : Fin 3), i ≠ j → ∀ (a b : Fin 2),
    rectangleSumInt costB (fun _ => 0) i j a b = 0 := by
  decide +kernel

/-- The rectangle through `(0, 0, 1)` spanned by players `0` and `1` does not vanish. -/
theorem costB_rectangleSumInt : rectangleSumInt costB ![0, 0, 1] 0 1 1 1 = -1 := by
  decide +kernel

theorem costB_not_exists_isExactPotential :
    ¬ ∃ Φ, IsExactPotential (fun i s => (costB i s : ℝ)) Φ := by
  rintro ⟨Φ, hΦ⟩
  have h := hΦ.rectangleSum_eq_zero ![0, 0, 1] (i := 0) (j := 1) (by decide) 1 1
  rw [rectangleSum_intCast, costB_rectangleSumInt] at h
  norm_num at h

/-- **False strengthening.** Requiring the four-corner condition only at one base profile does not
characterize exact potential games, already for three players with two actions each. -/
theorem not_forall_base_rectangle_imp_exists_isExactPotential :
    ¬ ∀ cost : Fin 3 → (Fin 3 → Fin 2) → ℝ,
      (∀ (i j : Fin 3), i ≠ j → ∀ (a b : Fin 2), rectangleSum cost (fun _ => 0) i j a b = 0) →
        ∃ Φ, IsExactPotential cost Φ := by
  intro h
  refine costB_not_exists_isExactPotential (h _ fun i j hij a b => ?_)
  rw [rectangleSum_intCast, costB_base_rectangleSumInt i j hij a b, Int.cast_zero]

end MathlibExtTest.GameTheory.ExactPotentialRectangle
