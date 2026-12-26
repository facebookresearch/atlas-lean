/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.ReachingDefinitions
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.EquivFin

/-!
# Tests for reaching definitions analysis

Two small control-flow graphs. In the first, a straight-line program `x = …; x = …; use x`, the
second assignment kills the first: the first definition reaches the point after itself but not
the use. In the second, a loop alternates an assignment to `x` and an assignment to `y`, and an
assignment to `x` sits in a part of the graph that the entry does not reach. Membership follows
from `mem_reachingDefinitions_of_reaches`; non-membership from an explicit solution of the
constraints, which lies above the least one.
-/

namespace Cslib.StaticAnalysis.ReachingDefinitions.Tests

open Cslib.Semantics.Rewriting

/-! ### A straight-line program: `entry; x = …; x = …; use x` -/

/-- Nodes `0 → 1 → 2 → 3`; nodes `1` and `2` assign the variable `0`. -/
def line : CFG (Fin 4) ℕ where
  graph := ⟨fun a _ b => b.val = a.val + 1⟩
  entry := 0
  assigned v := if v = 1 ∨ v = 2 then some 0 else none
  entry_no_pred _ h := by simp at h
  entry_not_assignment := by decide

/-- The first assignment, node `1`. -/
def line₁ : line.Definition := ⟨1, by decide⟩

/-- The second assignment, node `2`. -/
def line₂ : line.Definition := ⟨2, by decide⟩

/-- A definition reaches the point after itself. -/
example : line₁ ∈ reachingDefinitions line 1 :=
  mem_reachingDefinitions_of_reaches line
    ⟨fun _ => 1, 0, rfl, rfl, LTS.finiteRun_zero, fun _ _ => Or.inl rfl⟩

/-- The second assignment reaches the use. -/
example : line₂ ∈ reachingDefinitions line 3 := by
  refine mem_reachingDefinitions_of_reaches line
    ⟨fun i => if i = 0 then 2 else 3, 1, rfl, rfl, ?_, ?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨(), rfl⟩
  · intro i hi
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by decide)

/-- Nothing reaches the point after the entry. -/
example : reachingDefinitions line 0 = ∅ := reachingDefinitions_entry line

/-- An explicit solution: `{1}` after node `1`, `{2}` after nodes `2` and `3`. -/
def lineSol (v : Fin 4) : Set line.Definition :=
  {d | (v = 1 ∧ d.1 = 1) ∨ (2 ≤ v ∧ d.1 = 2)}

theorem mem_lineSol {v : Fin 4} {d : line.Definition} :
    d ∈ lineSol v ↔ (v = 1 ∧ d.1 = 1) ∨ (2 ≤ v ∧ d.1 = 2) :=
  Iff.rfl

theorem line_le_lineSol : reachingDefinitions line ≤ lineSol := by
  refine OrderHom.lfp_le _ fun v d hd => ?_
  change d ∈ constraint line lineSol v at hd
  rw [constraint_eq_gen_union_diff_kill] at hd
  obtain ⟨d, hd'⟩ := d
  simp only [Set.mem_union, Set.mem_sdiff, mem_gen, mem_join, mem_kill, mem_lineSol] at hd ⊢
  rcases hd with rfl | ⟨⟨w, hw, hdw⟩, hkill⟩
  · fin_cases d <;> simp_all [line]
  · change _ at hw
    simp only [line] at hw hkill
    fin_cases v <;> fin_cases w <;> fin_cases d <;> simp_all

/-- The second assignment kills the first: the first definition does not reach node `2`. -/
example : line₁ ∉ reachingDefinitions line 2 := fun h => by
  have := line_le_lineSol 2 h
  simp [mem_lineSol, line₁] at this

/-- Nor does it reach the use. -/
example : line₁ ∉ reachingDefinitions line 3 := fun h => by
  have := line_le_lineSol 3 h
  simp [mem_lineSol, line₁] at this

/-- Every node of the straight-line program is reachable from the entry, so the union-over-paths
characterization and the work-list theorem apply to it. -/
theorem line_reach (n : Fin 4) : line.graph.CanReach line.entry n := by
  refine LTS.finiteRun_canReach (ss := fun i => (Fin.ofNat 4 i)) (k := n.val) ?_ |>.trans ?_
  · intro i hi
    refine ⟨(), ?_⟩
    change (Fin.ofNat 4 (i + 1)).val = (Fin.ofNat 4 i).val + 1
    simp only [Fin.val_ofNat]
    omega
  · have : (Fin.ofNat 4 n.val : Fin 4) = n := by ext; simp
    rw [this]
    exact LTS.CanReach.refl _ _

example (v : Fin 4) :
    IsLUB (pathValues line.graph line.entry (fun j ℓ => transfer line j ℓ) ∅ v)
      (reachingDefinitions line v) :=
  isLUB_pathValues_reachingDefinitions line line_reach v

example : ∀ s, NormalForm (WorkList.Step (constraintMap line) (successors line))
    (⊥, Finset.univ) s → s.2 = ∅ ∧ s.1 = reachingDefinitions line :=
  (workList_reachingDefinitions line).2

/-! ### A loop and an unreachable assignment -/

/-- Edges `0 → 1`, `1 → 2` and `2 → 1`; node `1` assigns the variable `0`, node `2` the
variable `1`, and node `3`, which has no edges, the variable `0`. -/
def loop : CFG (Fin 4) ℕ where
  graph := ⟨fun a _ b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)⟩
  entry := 0
  assigned v := if v = 1 ∨ v = 3 then some 0 else if v = 2 then some 1 else none
  entry_no_pred _ h := by simp at h
  entry_not_assignment := by decide

/-- The assignment to `y` in the loop, node `2`. -/
def loop₂ : loop.Definition := ⟨2, by decide⟩

/-- The unreachable assignment, node `3`. -/
def loop₃ : loop.Definition := ⟨3, by decide⟩

/-- Around the loop, the assignment to `y` reaches the point after the assignment to `x`, which
does not kill it. -/
example : loop₂ ∈ reachingDefinitions loop 1 := by
  refine mem_reachingDefinitions_of_reaches loop
    ⟨fun i => if i = 0 then 2 else 1, 1, rfl, rfl, ?_, ?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨(), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · intro i hi
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by decide)

/-- An assignment that the entry does not reach still reaches the point after itself. -/
example : loop₃ ∈ reachingDefinitions loop 3 :=
  mem_reachingDefinitions_of_reaches loop
    ⟨fun _ => 3, 0, rfl, rfl, LTS.finiteRun_zero, fun _ _ => Or.inl rfl⟩

/-- An explicit solution: `{1, 2}` after nodes `1` and `2`, `{3}` after node `3`. -/
def loopSol (v : Fin 4) : Set loop.Definition :=
  {d | ((v = 1 ∨ v = 2) ∧ (d.1 = 1 ∨ d.1 = 2)) ∨ (v = 3 ∧ d.1 = 3)}

theorem mem_loopSol {v : Fin 4} {d : loop.Definition} :
    d ∈ loopSol v ↔ ((v = 1 ∨ v = 2) ∧ (d.1 = 1 ∨ d.1 = 2)) ∨ (v = 3 ∧ d.1 = 3) :=
  Iff.rfl

theorem loop_le_loopSol : reachingDefinitions loop ≤ loopSol := by
  refine OrderHom.lfp_le _ fun v d hd => ?_
  change d ∈ constraint loop loopSol v at hd
  rw [constraint_eq_gen_union_diff_kill] at hd
  obtain ⟨d, hd'⟩ := d
  simp only [Set.mem_union, Set.mem_sdiff, mem_gen, mem_join, mem_kill, mem_loopSol] at hd ⊢
  rcases hd with rfl | ⟨⟨w, hw, hdw⟩, hkill⟩
  · fin_cases d <;> simp_all [loop]
  · change _ at hw
    simp only [loop] at hw hkill
    fin_cases v <;> fin_cases w <;> fin_cases d <;> simp_all

/-- The unreachable assignment reaches no node of the loop. -/
example : loop₃ ∉ reachingDefinitions loop 1 := fun h => by
  have := loop_le_loopSol 1 h
  simp [mem_loopSol, loop₃] at this

end Cslib.StaticAnalysis.ReachingDefinitions.Tests
