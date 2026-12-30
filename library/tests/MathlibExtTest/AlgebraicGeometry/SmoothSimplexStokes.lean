/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SmoothSimplexStokes

/-! The endpoint and triangle signs on actual smooth simplices. -/

open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels
open scoped Simplicial Manifold ContDiff

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [ExteriorTheory ℝ (Coordinates n) M]
  [SmoothSingularSource (n := n) (M := M)]

local notation "S" => smoothSingularSet (n := n) (M := M)
local notation "ι" => integrateSmoothSimplex (n := n) (M := M)

example (σ : S _⦋1⦌) (α : GlobalForms ℝ (Coordinates n) M 0) :
    ι 1 (d ℝ (Coordinates n) M 0 α) σ =
      ι 0 α ((S).δ 0 σ) - ι 0 α ((S).δ 1 σ) := by
  rw [integrateSmoothSimplex_d]
  simp [Fin.sum_univ_two, sub_eq_add_neg]

example (σ : S _⦋2⦌) (α : GlobalForms ℝ (Coordinates n) M 1) :
    ι 2 (d ℝ (Coordinates n) M 1 α) σ =
      ι 1 α ((S).δ 0 σ) - ι 1 α ((S).δ 1 σ) + ι 1 α ((S).δ 2 σ) := by
  rw [integrateSmoothSimplex_d]
  simp [Fin.sum_univ_three, sub_eq_add_neg]
