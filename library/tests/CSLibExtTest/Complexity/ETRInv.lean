/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.ETRInv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the problem ETR-INV -/

namespace Cslib.Complexity.ETRInv

open Equation

/-- The instance `x₀ = 1`, `x₀ + x₀ = x₁`, `x₁ · x₂ = 1`, with the repeated variable of an
equation `x + x = z`. -/
private abbrev doubling : Instance :=
  ⟨3, [eqOne 0, add 0 0 1, inv 1 2]⟩

/-- A solution is `(1, 2, 1/2)`, a point of `[1/2, 2]³`, so the instance is a yes-instance. -/
example : doubling ∈ etrInv := by
  refine (mem_etrInv_iff _).2 ⟨![1, 2, 1 / 2], ?_⟩
  rw [Instance.mem_solutions_iff]
  refine ⟨fun i => ?_, fun e he => ?_⟩
  · fin_cases i <;> norm_num
  · simp only [doubling, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> norm_num

/-- The instance `x₀ = 1`, `x₀ + x₀ = x₁`, `x₁ + x₁ = x₂` forces `x₂ = 4`, outside `[1/2, 2]`, so
it is a no-instance. -/
private abbrev quadrupling : Instance :=
  ⟨3, [eqOne 0, add 0 0 1, add 1 1 2]⟩

example : quadrupling ∉ etrInv := by
  rw [mem_etrInv_iff]
  rintro ⟨v, hv⟩
  obtain ⟨hrange, heq⟩ := (Instance.mem_solutions_iff _ v).1 hv
  have h0 : v 0 = 1 := (holds_eqOne v 0).1 (heq _ (by simp [quadrupling]))
  have h1 : v 0 + v 0 = v 1 := (holds_add v 0 0 1).1 (heq _ (by simp [quadrupling]))
  have h2 : v 1 + v 1 = v 2 := (holds_add v 1 1 2).1 (heq _ (by simp [quadrupling]))
  have hle : v 2 ≤ 2 := (hrange 2).2
  linarith

/-- The instance with no equations and one variable is a yes-instance: the point `1` solves it.
-/
example : (⟨1, []⟩ : Instance) ∈ etrInv :=
  (mem_etrInv_iff _).2
    ⟨fun _ => 1, (Instance.mem_solutions_iff _ _).2 ⟨fun _ => ⟨by norm_num, by norm_num⟩, by simp⟩⟩

/-- Every point of `[1/2, 2]` solves the instance with no equations and one variable. -/
example (a : ℝ) (ha : a ∈ Set.Icc (1 / 2 : ℝ) 2) :
    (fun _ => a) ∈ (⟨1, []⟩ : Instance).solutions :=
  (Instance.mem_solutions_iff _ _).2 ⟨fun _ => ha, by simp⟩

/-- The instance with no variables and no equations is a yes-instance: the empty point solves it.
-/
example : (⟨0, []⟩ : Instance) ∈ etrInv :=
  (mem_etrInv_iff _).2 ⟨Fin.elim0, (Instance.mem_solutions_iff _ _).2 ⟨fun i => i.elim0, by simp⟩⟩

end Cslib.Complexity.ETRInv
