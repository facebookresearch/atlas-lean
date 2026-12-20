/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Charpoly.PrescribedMinpoly
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.Ring

open Module LinearMap Polynomial Complex

noncomputable section

private abbrev L : ℂ[X] := X - C I
private abbrev M : ℂ[X] := X - C (-2)

-- Add two copies of i and one copy of -2 to the characteristic polynomial without raising
-- either exponent in the minimal polynomial. In particular, the quotient has a repeated root.
example : ∃ T : End ℂ (Fin 6 → ℂ), minpoly ℂ T = L ^ 2 * M ∧ T.charpoly = L ^ 4 * M ^ 2 := by
  have hL := monic_X_sub_C I
  have hM := monic_X_sub_C (-2 : ℂ)
  have hd : L ^ 2 * M ∣ L ^ 4 * M ^ 2 := ⟨L ^ 2 * M, by ring⟩
  have hr (z : ℂ) : (L ^ 2 * M).IsRoot z ↔ (L ^ 4 * M ^ 2).IsRoot z := by simp [IsRoot]
  have h := End.exists_minpoly_eq_and_charpoly_eq (L ^ 2 * M) (L ^ 4 * M ^ 2)
    ((hL.pow 2).mul hM) ((hL.pow 4).mul (hM.pow 2)) hd hr
  have hn : (L ^ 4 * M ^ 2).natDegree = 6 := by
    rw [natDegree_mul (hL.pow 4).ne_zero (hM.pow 2).ne_zero]; simp
  rwa [hn] at h

-- Divisibility alone cannot introduce the new eigenvalue 1.
example : ¬ ∃ T : End ℂ (Fin 2 → ℂ), minpoly ℂ T = X ∧ T.charpoly = X * (X - 1) := by
  rintro ⟨T, hp, hq⟩
  have h₁ : T.HasEigenvalue 1 := (T.hasEigenvalue_iff_isRoot_charpoly 1).mpr (by simp [hq, IsRoot])
  have h := End.isRoot_of_hasEigenvalue h₁
  simp [hp, IsRoot] at h

-- Degree zero needs no extra assumption on the pair of monic polynomials.
example : ∃ T : End ℂ (Fin 0 → ℂ), minpoly ℂ T = 1 ∧ T.charpoly = 1 := by
  have h := End.exists_minpoly_eq_and_charpoly_eq 1 1 monic_one monic_one dvd_rfl (fun _ => Iff.rfl)
  rwa [natDegree_one] at h
