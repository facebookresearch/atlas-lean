/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Eigenspace.RealAdjointMinpoly
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

open Module LinearMap Polynomial Set

-- On a line the involution relation by itself gives too large an annihilating polynomial.
example : let A : End ℝ (End ℝ ℝ) := adjoint.toLinearMap
    minpoly ℝ A = X - 1 ∧ ¬ A.HasEigenvalue (-1) := by
  intro A
  obtain ⟨hp, he⟩ := minpoly_and_hasEigenvalue_adjoint (V := ℝ)
  refine ⟨by simpa [A] using hp, ?_⟩
  rw [he]; norm_num

-- Dimension two is already sufficient to see both eigenvalues and the quadratic minpoly.
example : let V := EuclideanSpace ℝ (Fin 2)
    let A : End ℝ (End ℝ V) := adjoint.toLinearMap
    minpoly ℝ A = X ^ 2 - 1 ∧ {μ | A.HasEigenvalue μ} = {1, -1} := by
  intro V A
  have hn : finrank ℝ V = 2 := finrank_euclideanSpace_fin
  obtain ⟨hp, he⟩ := minpoly_and_hasEigenvalue_adjoint (V := V)
  refine ⟨by simpa [A, hn] using hp, ?_⟩
  ext μ; simpa [hn, A] using he μ

-- The scalar field matters: complex adjunction on endomorphisms of a complex line cannot
-- be represented by a complex-linear map, since it sends i·I to -i·I.
example : ¬ ∃ L : End ℂ (End ℂ ℂ), ∀ S, L S = adjoint S := by
  rintro ⟨L, hL⟩
  have h := hL (Complex.I • (1 : End ℂ ℂ))
  rw [map_smul, hL 1, adjoint_one, map_smulₛₗ, adjoint_one, Complex.conj_I] at h
  have hh := congrArg (fun S : End ℂ ℂ => (S 1).im) h
  norm_num at hh
