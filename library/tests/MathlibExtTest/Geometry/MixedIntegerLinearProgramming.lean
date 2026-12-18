/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MixedIntegerLinearProgramming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! Tests of mixed-integer feasibility through the ordinary public import. -/

open MathlibExt.Geometry MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry Matrix

private theorem half_not_integer : ¬∃ z : ℤ, (z : ℝ) = 1 / 2 := by
  rintro ⟨z, hz⟩
  have h : (2 : ℝ) * (z : ℝ) = 1 := by rw [hz]; norm_num
  have h' : (2 : ℤ) * z = 1 := by exact_mod_cast h
  omega

private noncomputable def freeLP : LinearProgram 2 0 where
  c := 0
  b := 0
  A := 0

private noncomputable def mixedPoint : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 1 / 2

-- The same fractional coordinate is allowed when continuous, but not when selected.
example : mixedPoint ∈ (⟨freeLP, {0}⟩ : MixedIntegerLinearProgram 2 0).feasible ∧
    mixedPoint ∉ (⟨freeLP, Finset.univ⟩ : MixedIntegerLinearProgram 2 0).feasible := by
  refine ⟨(MixedIntegerLinearProgram.mem_feasible_iff _).mpr ?_, ?_⟩
  · refine ⟨⟨fun i ↦ Fin.elim0 i, ?_⟩, ?_⟩
    · intro j
      by_cases hj : j = 0 <;> norm_num [mixedPoint, hj]
    · intro j hj
      have h0 : j = 0 := Finset.mem_singleton.mp hj
      exact ⟨1, by norm_num [mixedPoint, h0]⟩
  · intro hx
    obtain ⟨_, z, hz⟩ := (MixedIntegerLinearProgram.mem_feasible_univ_iff freeLP).mp hx
    exact half_not_integer ⟨z 1, by simpa [mixedPoint] using hz 1⟩

-- The two inequalities force the first coordinate to be exactly one half.
private noncomputable def halfLP : LinearProgram 2 2 where
  c := 0
  b := fun i ↦ if i = 0 then 1 / 2 else -(1 / 2)
  A := Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 else -1) else 0

private theorem halfLP_mulVec_apply (x : Fin 2 → ℝ) (i : Fin 2) :
    (halfLP.A *ᵥ x) i = if i = 0 then x 0 else -x 0 := by
  by_cases hi : i = 0 <;> simp [halfLP, Matrix.mulVec, dotProduct, hi]

private theorem halfLP_feasible_iff (x : Fin 2 → ℝ) :
    x ∈ halfLP.feasible ↔ x 0 = 1 / 2 ∧ 0 ≤ x := by
  rw [LinearProgram.mem_feasible_iff]
  constructor
  · rintro ⟨h, hn⟩
    have h0 := h (0 : Fin 2)
    have h1 := h (1 : Fin 2)
    change (halfLP.A *ᵥ x) 0 ≤ halfLP.b 0 at h0
    change (halfLP.A *ᵥ x) 1 ≤ halfLP.b 1 at h1
    rw [halfLP_mulVec_apply] at h0 h1
    have hu : x 0 ≤ (1 / 2 : ℝ) := by simpa [halfLP] using h0
    have hl : (1 / 2 : ℝ) ≤ x 0 := by simpa [halfLP] using h1
    exact ⟨le_antisymm hu hl, hn⟩
  · rintro ⟨h, hn⟩
    refine ⟨fun i ↦ ?_, hn⟩
    rw [halfLP_mulVec_apply]
    by_cases hi : i = 0 <;> simp [halfLP, hi, h]

example : (⟨halfLP, ∅⟩ : MixedIntegerLinearProgram 2 2).feasible.Nonempty := by
  rw [MixedIntegerLinearProgram.feasible_empty]
  exact ⟨fun _ ↦ 1 / 2, (halfLP_feasible_iff _).mpr ⟨rfl, fun _ ↦ by norm_num⟩⟩

example : ¬(⟨halfLP, {0}⟩ : MixedIntegerLinearProgram 2 2).feasible.Nonempty := by
  rintro ⟨x, hx⟩
  obtain ⟨hreal, hint⟩ := (MixedIntegerLinearProgram.mem_feasible_iff _).mp hx
  obtain ⟨z, hz⟩ := hint 0 (Finset.mem_singleton_self _)
  exact half_not_integer ⟨z, hz.trans ((halfLP_feasible_iff x).mp hreal).1⟩
