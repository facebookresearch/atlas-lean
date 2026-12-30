/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.UniformEvaluationWords

/-! A coordinate survives calibration, and a different block count erases it. -/

open MathlibExt.GroupTheory.LocallyFiniteVarietyLattice


example (n : ℕ) (i : Fin n) :
    ∃ (w : Word) (ρ : Word →* TestGroup n) (a : Arrays n),
      ρ w = Extension.embed a ∧ readAt i a = 1 := by
  obtain ⟨w, hw⟩ := coordinate_word i
  obtain ⟨ρ, hρ⟩ := weight_one n
  obtain ⟨a, ha, h⟩ := hw n ρ
  exact ⟨w, ρ, a, ha, by rw [h, ite_eq_left rfl, hρ]⟩

example (ρ : Word →* TestGroup 2) : weight 3 ρ = 0 :=
  weight_zero (by decide) ρ
