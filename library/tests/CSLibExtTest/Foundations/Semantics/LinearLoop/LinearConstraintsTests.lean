/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LinearLoop.LinearConstraints
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Regression tests for rational and integer linear-constraint loops. -/

open Cslib.Semantics.LinearLoop
open scoped Matrix

-- The guard is x ≤ 0; the rows -x + x' ≤ 1 and x - x' ≤ -1 give x' = x + 1.
private def incPath : LinearConstraintPath 1 where
  guardRows := 1
  updateRows := 2
  B := !![1]
  b := ![0]
  A := Matrix.fromCols !![-1; 1] !![1; -1]
  c := ![1, -1]

-- The two guard rows give x = 0; the update requires x' = 1/2.
private def halfPath : LinearConstraintPath 1 where
  guardRows := 2
  updateRows := 2
  B := !![-1; 1]
  b := ![0, 0]
  A := Matrix.fromCols 0 !![1; -1]
  c := ![1 / 2, -(1 / 2)]

private theorem inc_guard (x : Fin 1 → ℚ) : x ∈ incPath.conditionPolyhedron ↔ x 0 ≤ 0 := by
  rw [incPath.conditionPolyhedron_eq_iInter]
  simp [incPath, dotProduct]

private theorem inc_update (x y : Fin 1 → ℚ) :
    incPath.A *ᵥ Sum.elim x y ≤ incPath.c ↔ y 0 = x 0 + 1 := by
  change (∀ i : Fin 2, (incPath.A *ᵥ Sum.elim x y) i ≤ incPath.c i) ↔ _
  simp [incPath, dotProduct, Fin.forall_fin_two]
  constructor
  · rintro ⟨h₁, h₂⟩
    linarith
  · intro h
    constructor <;> linarith

private theorem half_guard (x : Fin 1 → ℚ) : x ∈ halfPath.conditionPolyhedron ↔ x 0 = 0 := by
  rw [halfPath.conditionPolyhedron_eq_iInter]
  simp [halfPath, dotProduct, Fin.forall_fin_two, le_antisymm_iff, and_comm]

private theorem half_update (x y : Fin 1 → ℚ) :
    halfPath.A *ᵥ Sum.elim x y ≤ halfPath.c ↔ y 0 = 1 / 2 := by
  change (∀ i : Fin 2, (halfPath.A *ᵥ Sum.elim x y) i ≤ halfPath.c i) ↔ _
  simp [halfPath, dotProduct, Fin.forall_fin_two, le_antisymm_iff]

-- Exact membership in the stacked system: the guard depends on x, not on the successor.
example (x y : Fin 1 → ℚ) :
    Sum.elim x y ∈ incPath.transitionPolyhedron ↔ x 0 ≤ 0 ∧ y 0 = x 0 + 1 := by
  rw [incPath.mem_transitionPolyhedron_iff, inc_guard, inc_update]

private theorem alternatives_iff (x y : Fin 1 → ℚ) :
    (∃ P ∈ [incPath, halfPath], x ∈ P.conditionPolyhedron ∧ P.A *ᵥ Sum.elim x y ≤ P.c) ↔
      (x 0 ≤ 0 ∧ y 0 = x 0 + 1) ∨ (x 0 = 0 ∧ y 0 = 1 / 2) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left,
    inc_guard, inc_update, half_guard, half_update]

-- Exactly two rational successors at the common endpoint of the guards.
example (y : Fin 1 → ℚ) :
    RationalStep [incPath, halfPath] ![0] y ↔ y 0 = 1 ∨ y 0 = 1 / 2 := by
  rw [rationalStep_iff, alternatives_iff]
  norm_num

-- At x = 1 both guards fail, so no update is available.
example (y : Fin 1 → ℚ) : ¬ RationalStep [incPath, halfPath] ![1] y := by
  rw [rationalStep_iff, alternatives_iff]
  norm_num

-- An integer successor cannot be a half; the other path still gives the successor 1.
example (y : Fin 1 → ℤ) : IntegerStep [incPath, halfPath] ![0] y ↔ y 0 = 1 := by
  have hhalf : (y 0 : ℚ) ≠ 1 / 2 := by
    intro h
    have hq : ((2 * y 0 : ℤ) : ℚ) = 1 := by push_cast; linarith
    have hz : 2 * y 0 = 1 := by exact_mod_cast hq
    omega
  rw [integerStep_iff, alternatives_iff]
  norm_num [hhalf]

-- A client calls the single-path relation to take the enabled boundary step.
example : RationalStep [incPath] ![0] ![1] := by
  apply (rationalStep_iff _ _ _).2
  exact ⟨incPath, List.mem_singleton_self _, (inc_guard _).2 (by norm_num),
    (inc_update _ _).2 (by norm_num)⟩

-- The integer relation can use a later alternative, including on negative states.
example : IntegerStep [halfPath, incPath] ![-2] ![-1] := by
  apply (integerStep_iff _ _ _).2
  exact ⟨incPath, List.mem_cons_of_mem _ (List.mem_singleton_self _),
    (inc_guard _).2 (by norm_num), (inc_update _ _).2 (by norm_num)⟩

private def unconstrained : LinearConstraintPath 1 where
  guardRows := 0
  updateRows := 0
  B := 0
  b := 0
  A := 0
  c := 0

-- Vacuous rows and an empty alternative list have different meanings.
example (x y : Fin 1 → ℚ) : RationalStep [unconstrained] x y := by
  refine (rationalStep_iff _ _ _).2 ⟨unconstrained, List.mem_singleton_self _, ?_, ?_⟩
  · rw [unconstrained.conditionPolyhedron_eq_iInter, Set.mem_iInter]
    exact fun i ↦ Fin.elim0 i
  · exact fun i ↦ Fin.elim0 i

example (x y : Fin 1 → ℚ) : ¬ RationalStep [] x y := by
  simp [rationalStep_iff]
