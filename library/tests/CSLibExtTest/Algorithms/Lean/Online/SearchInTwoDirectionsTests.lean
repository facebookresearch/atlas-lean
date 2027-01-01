/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Online.SearchInTwoDirections
import Mathlib.Tactic.NormNum

/-!
# Tests for searching in two directions

* Doubling, distance `1`: the target on the first side is found after a walk of `1`, the target on
  the second side after a walk of `2 · 1 + 1 = 3`.
* Doubling, distance `1 + 1/100` on the first side: found on the trip to `4`, after a walk of
  `2 (1 + 2) + 1 + 1/100`.
* A strategy that searches only one side: the targets on the second side are never found, so it has
  no finite ratio.
* Doubling, distance `2^15 + 1` on the second side: a walk of `9 (2^15 + 1) - 10`.
* Constant turning points: targets beyond them are never found.
* A known distance `5`: walks `5` and `15`.

Every hypothesis of the statements is proved.
-/

open Cslib.Algorithms.Lean.Online.SearchInTwoDirections

namespace CSLibExtTest.Algorithms.Lean.Online.SearchInTwoDirections

/-- **Doubling at distance one.** With the turning points $1, 2, 4, \dots$, a target at distance
$1$ on the first side is found on the trip $0$ after a walk of $1$, and a target at distance $1$
on the second side is found on the trip $1$ after a walk of $3$. -/
theorem doubling_distance_one :
    (IsFirstReach (fun t => (2 : ℝ) ^ t) (sideOf 0) 1 0 ∧
        walkLength (fun t => (2 : ℝ) ^ t) 1 0 = 1) ∧
      IsFirstReach (fun t => (2 : ℝ) ^ t) (sideOf 1) 1 1 ∧
        walkLength (fun t => (2 : ℝ) ^ t) 1 1 = 3 := by
  refine ⟨⟨⟨rfl, by norm_num, fun j hj => absurd hj (Nat.not_lt_zero j)⟩, by
    simp [walkLength]⟩, ⟨rfl, by norm_num, fun j hj hjs => ?_⟩, by simp [walkLength]; norm_num⟩
  have : j = 0 := by omega
  subst this
  simp [sideOf] at hjs

/-- **Doubling just beyond one.** With the turning points $1, 2, 4, \dots$, a target at distance
$1 + 1/100$ on the first side is found on the trip $2$, to distance $4$, after a walk of
$2(1 + 2) + 1 + 1/100$. -/
theorem doubling_just_beyond_one :
    IsFirstReach (fun t => (2 : ℝ) ^ t) (sideOf 0) (1 + 1 / 100) 2 ∧
      walkLength (fun t => (2 : ℝ) ^ t) (1 + 1 / 100) 2 = 2 * (1 + 2) + (1 + 1 / 100) := by
  obtain ⟨-, h, -⟩ := doubling
  have := h 0 (1 + 1 / 100) (by norm_num) (by norm_num)
  refine ⟨this.1, ?_⟩
  rw [this.2]
  norm_num

/-- **Close to the factor nine.** With the turning points $1, 2, 4, \dots$, a target at distance
$32769 = 2^{15} + 1$ on the second side is found on the trip $17$, after a walk of
$294911 = 9 \cdot 32769 - 10$. -/
theorem doubling_close_to_nine :
    IsFirstReach (fun t => (2 : ℝ) ^ t) (sideOf 15) 32769 17 ∧
      walkLength (fun t => (2 : ℝ) ^ t) 32769 17 = 9 * 32769 - 10 := by
  obtain ⟨-, h, -⟩ := doubling
  have := h 15 32769 (by norm_num) (by norm_num)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

/-- **Searching only one side.** On even trips the explorer goes to distance $2^i$ on the side $0$;
on odd trips the turning distance is $0$. A target at distance $1$ on the side $1$ is never found,
so the strategy has no finite ratio. -/
theorem searches_only_one_side (c : ℝ) :
    (∀ i, ¬ IsFirstReach (fun i => if i % 2 = 0 then (2 : ℝ) ^ i else 0) (sideOf 1) 1 i) ∧
      ¬ HasRatio (fun i => if i % 2 = 0 then (2 : ℝ) ^ i else 0) c := by
  have h : ∀ i, ¬ IsFirstReach (fun i => if i % 2 = 0 then (2 : ℝ) ^ i else 0) (sideOf 1) 1 i := by
    rintro i ⟨hi, hd, -⟩
    simp only [sideOf] at hi
    simp only [show i % 2 ≠ 0 by omega, ↓reduceIte] at hd
    norm_num at hd
  refine ⟨h, fun H => ?_⟩
  obtain ⟨i, hi, -⟩ := H (sideOf 1) 1 le_rfl
  exact h i hi

/-- **Constant turning points.** If every trip goes to distance $1$, a target at distance $2$ is
never found, so no number $c$ is a ratio of the strategy. -/
theorem constant_turning_points (c : ℝ) (s : Fin 2) :
    (∀ i, ¬ IsFirstReach (fun _ => (1 : ℝ)) s 2 i) ∧ ¬ HasRatio (fun _ => (1 : ℝ)) c := by
  have h : ∀ i, ¬ IsFirstReach (fun _ => (1 : ℝ)) s 2 i := by
    rintro i ⟨-, hd, -⟩
    norm_num at hd
  exact ⟨h, fun H => by obtain ⟨i, hi, -⟩ := H s 2 (by norm_num); exact h i hi⟩

/-- **Known distance five.** With every turning distance equal to $5$, the walk formulas for the
trips $0$ and $1$ give $5$ and $15$, respectively. -/
theorem known_distance_five :
    walkLength (fun _ => (5 : ℝ)) 5 0 = 5 ∧ walkLength (fun _ => (5 : ℝ)) 5 1 = 15 := by
  obtain ⟨⟨-, h0⟩, ⟨-, h1⟩, -⟩ := known_distance 5
  exact ⟨h0, by rw [h1]; norm_num⟩

end CSLibExtTest.Algorithms.Lean.Online.SearchInTwoDirections
