/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.Centrosymmetric

/-! # Fourier reconstruction in the smallest nonempty even order -/

@[expose] public section

open Matrix Matrix.Centrosymmetric

example (x y : ℝ) :
    ofBlocks (of fun _ _ : Fin 1 => x) (of fun _ _ : Fin 1 => y) (.inl 0) (.inr 0) =
      (x - y) / 2 := rfl

example (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ L, (∀ i j, L (reflect i) (reflect j) = L i j) ∧
      NormedSpace.exp L = ofBlocks (NormedSpace.exp X) (NormedSpace.exp Y) :=
  (exists_log_iff _ _).2 ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩

-- Even one fixed state has distinct primary logarithms, unlike the empty state space.
example : Function.Injective (fun k : ℤ =>
    algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) (k * (2 * Real.pi * Complex.I))) := by
  have h := primary_log_integer_shifts (1 : Matrix (Fin 1) (Fin 1) ℂ) 0
    (by intro i j; simp [Matrix.one_apply]) (by simp) ⟨0, by simp⟩
  simpa only [zero_add] using h.1

-- A repeated negative eigenvalue on a nontrivial Jordan block is no obstruction to a
-- complex primary logarithm, although a principal logarithm on the usual cut is unavailable.
example : ∃ p : Polynomial ℂ,
    NormedSpace.exp (Polynomial.aeval (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) p) =
      !![-1, 1; 0, -1] := by
  apply Matrix.exists_primary_log_of_isUnit
  rw [Matrix.isUnit_iff_isUnit_det]
  norm_num [Matrix.det_fin_two]
