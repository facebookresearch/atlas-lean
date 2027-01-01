/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.AnalyticSubvariety
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Regression tests for the ambient set and finite local systems of equations. -/

open Set TopologicalSpace
open MathlibExt.SeveralComplexVariables
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.AnalyticCyclePairings

-- The same punctured line is a subvariety of itself and fails in the full line.
example : IsAnalyticSubvariety ({0}ᶜ : Set (Coordinates 1)) {0}ᶜ ∧
    ¬ IsAnalyticSubvariety (univ : Set (Coordinates 1)) {0}ᶜ := by
  obtain ⟨_, h⟩ := puncturedLine_isLocalVariety_not_isAnalyticSubvariety
  refine ⟨?_, h⟩
  have ho : IsOpen ({0}ᶜ : Set (Coordinates 1)) := isClosed_singleton.isOpen_compl
  refine ⟨ho, Subset.rfl, fun p hp ↦
    ⟨Fin 0, {0}ᶜ, ho, hp, Subset.rfl, Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩⟩
  exact fun _ hz ↦ ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ hz⟩

-- A single coordinate equation gives a manifold analytic set and an ambient subvariety.
private def axis : Set (Coordinates 2) := {z | z 0 = 0}

example : IsAnalyticSubvariety univ axis := by
  have h : IsAnalyticSet 2 (⊤ : Opens (Coordinates 2)) (Subtype.val ⁻¹' axis) := by
    apply (isAnalyticSet_iff_finite_local_equations _ axis).mpr
    intro p hp
    refine ⟨1, univ, isOpen_univ, mem_univ p, Subset.rfl, fun _ z ↦ z 0, ?_, ?_⟩
    · intro i
      exact ((contDiff_piLp_apply 2).differentiable one_ne_zero).differentiableOn
    · exact fun _ _ ↦ ⟨fun hz _ ↦ hz, fun hz ↦ hz 0⟩
  exact isAnalyticSubvariety_of_isAnalyticSet (subset_univ axis) h
