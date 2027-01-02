/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Basic
import PhyslibExt.Relativity.KerrHorizons

/-! # Tests for the coordinate causal notions of `PhyslibExt.Relativity.KerrHorizons` -/

namespace PhyslibExtTest.Relativity.KerrHorizons

open Matrix WantedExt.Physics

/-- The two-dimensional Minkowski metric `diag(-1, 1)`, constant in the coordinates `(t, x)`. -/
noncomputable abbrev minkowski2 : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ diagonal ![-1, 1]

lemma minkowski2_inv (x : Fin 2 → ℝ) : (minkowski2 x)⁻¹ = diagonal ![-1, 1] := by
  rw [inv_eq_left_inv]
  rw [diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

-- The differential `dt` is timelike.
example (x : Fin 2 → ℝ) : IsTimelikeCoordDifferential minkowski2 0 x := by
  simp [IsTimelikeCoordDifferential, minkowski2_inv]

-- The level sets `{t = c}` are spacelike and the level sets `{x = c}` are timelike.
example (c : ℝ) : IsSpacelikeLevelSet minkowski2 Set.univ 0 c :=
  ⟨⟨fun _ ↦ c, trivial, rfl⟩, fun x _ _ ↦ by simp [minkowski2_inv]⟩

example (c : ℝ) : IsTimelikeLevelSet minkowski2 Set.univ 1 c :=
  ⟨⟨fun _ ↦ c, trivial, rfl⟩, fun x _ _ ↦ by simp [minkowski2_inv]⟩

-- No level set of a coordinate is null, and the empty set has no null level set.
example (k : Fin 2) (c : ℝ) : ¬IsNullLevelSet minkowski2 Set.univ k c := by
  rintro ⟨-, h⟩
  have := h (fun _ ↦ c) trivial rfl
  fin_cases k <;> simp [minkowski2_inv] at this

example (k : Fin 2) (c : ℝ) : ¬IsNullLevelSet minkowski2 ∅ k c := by
  rintro ⟨⟨x, hx, -⟩, -⟩
  exact hx

-- The constant field `∂_t` is a time orientation.
example : IsTimeOrientation minkowski2 Set.univ (fun _ ↦ ![1, 0]) :=
  ⟨contDiffOn_const, fun x _ ↦ by simp [dotProduct, mulVec, diagonal, Fin.sum_univ_two]⟩

end PhyslibExtTest.Relativity.KerrHorizons
