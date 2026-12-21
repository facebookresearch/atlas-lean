/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.ClusterTaskPlacement

/-!
# Tests for cluster task placement

A cell of two machines with one resource and no resident tasks: machine `0` fails its hard
constraint and machine `1` has two free units. A pending task that needs one unit is placed on
machine `1` with no evictions; a task that needs three units is placed nowhere, after every
machine is examined. With relaxed examination that stops at the first feasible machine and the
order `1, 0`, only machine `1` is examined.
-/

open scoped NNReal

namespace CSLibExtTest.ComputerScience.ClusterTaskPlacement

open _root_.ClusterTaskPlacement

/-- Machine `0` fails its hard constraint, machine `1` has two free units, and no task runs. -/
noncomputable def cell (need : ℝ≥0) : Problem (Fin 2) Unit Unit Unit where
  machines := [0, 1]
  machines_nodup := by decide
  hardConstraint m _ := m = 1
  demand _ := need
  free _ _ := 2
  resident _ := []
  resident_nodup _ := List.nodup_nil
  priority _ := 0
  pendingPriority := 1
  usage _ _ := 0
  canEvict _ _ := false

theorem capacityAfter_cell_nil (need : ℝ≥0) (m : Fin 2) (j : Unit) :
    capacityAfter (cell need) m [] j = 2 := by
  simp [capacityAfter, cell]

theorem feasible_cell_iff (need : ℝ≥0) (m : Fin 2) : Feasible (cell need) m ↔ m = 1 ∧ need ≤ 2 := by
  have hev : evictable (cell need) m = [] := by simp [evictable, cell]
  simp only [Feasible, hev, capacityAfter_cell_nil]
  exact ⟨fun h => ⟨h.1 (), h.2 ()⟩, fun h => ⟨fun _ => h.1, fun _ => h.2⟩⟩

/-- Full examination, one unit needed: the task goes to machine `1`, with no evictions. -/
example (score : {m : Fin 2 // Feasible (cell 1) m} → ℕ) (enough : {e : ℕ → Prop // ¬e 0}) :
    (clusterTaskPlacement (cell 1) score ⟨[0, 1], .refl _⟩ false enough).1.2.map
      (fun x => (x.1.val, x.2)) = some (1, []) := by
  generalize clusterTaskPlacement (cell 1) score ⟨[0, 1], .refl _⟩ false enough = run
  obtain ⟨⟨examined, choice⟩, hex, hspec⟩ := run
  obtain ⟨-, hall⟩ := hex
  simp only [Bool.false_eq_true, ↓reduceIte] at hall
  subst hall
  cases choice with
  | none =>
    exact absurd ((feasible_cell_iff 1 1).mpr ⟨rfl, by norm_num⟩) (hspec 1 (by simp))
  | some c =>
    obtain ⟨⟨m, hm⟩, evicted⟩ := c
    obtain ⟨-, -, ordered, -, -, -, -, hmin⟩ := hspec
    obtain ⟨rfl, -⟩ := (feasible_cell_iff 1 m).mp hm
    cases evicted with
    | nil => rfl
    | cons t ts =>
      refine absurd (fun j => ?_) (hmin 0 (by simp))
      simp only [List.take_zero, capacityAfter_cell_nil]
      exact (by norm_num : (1 : ℝ≥0) ≤ 2)

/-- Full examination, three units needed: no machine is feasible, so the task is placed nowhere,
after both machines are examined. -/
example (score : {m : Fin 2 // Feasible (cell 3) m} → ℕ) (enough : {e : ℕ → Prop // ¬e 0}) :
    (clusterTaskPlacement (cell 3) score ⟨[0, 1], .refl _⟩ false enough).1 = ([0, 1], none) := by
  generalize clusterTaskPlacement (cell 3) score ⟨[0, 1], .refl _⟩ false enough = run
  obtain ⟨⟨examined, choice⟩, hex, -⟩ := run
  obtain ⟨-, hall⟩ := hex
  simp only [Bool.false_eq_true, ↓reduceIte] at hall
  subst hall
  cases choice with
  | none => rfl
  | some c => exact absurd ((feasible_cell_iff 3 _).mp c.1.2).2 (by norm_num)

/-- Relaxed examination that stops once one feasible machine is found, with the order `1, 0`:
only machine `1` is examined. -/
example (score : {m : Fin 2 // Feasible (cell 1) m} → ℕ) :
    (clusterTaskPlacement (cell 1) score ⟨[1, 0], List.Perm.swap 0 1 []⟩ true
      ⟨fun c => 1 ≤ c, by simp⟩).1.1 = [1] := by
  generalize clusterTaskPlacement (cell 1) score ⟨[1, 0], List.Perm.swap 0 1 []⟩ true
    ⟨fun c => 1 ≤ c, by simp⟩ = run
  obtain ⟨⟨examined, choice⟩, hex, -⟩ := run
  obtain ⟨hpre, hstop, hmin⟩ := hex
  have h0 : ¬Feasible (cell 1) 0 := fun h => absurd ((feasible_cell_iff 1 0).mp h).1 (by decide)
  have h1 : Feasible (cell 1) 1 := (feasible_cell_iff 1 1).mpr ⟨rfl, by norm_num⟩
  have hc0 : feasibleCount (cell 1) [] = 0 := by simp [feasibleCount]
  have hc1 : feasibleCount (cell 1) [1] = 1 := by simp [feasibleCount, h1]
  dsimp only at hpre hstop hmin
  rcases List.prefix_cons_iff.mp hpre with rfl | ⟨rest, rfl, hrest⟩
  · simp [hc0] at hstop
  · rcases List.prefix_cons_iff.mp hrest with rfl | ⟨rest', rfl, -⟩
    · rfl
    · exact (hmin 1 (by simp) (by simp [hc1])).elim

end CSLibExtTest.ComputerScience.ClusterTaskPlacement
