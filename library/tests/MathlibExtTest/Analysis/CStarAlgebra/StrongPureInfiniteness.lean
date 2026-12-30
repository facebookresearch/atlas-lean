/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.CStarAlgebra.StrongPureInfiniteness
import Mathlib.Tactic.Linarith

/-! # Two-corner diagonalization examples -/

open scoped ComplexOrder

namespace CStarAlgebra

private theorem scalarPair : TwoCornerApproximation (0 : ℂ) 1 Complex.I 0 1 1 1 := by
  simp [TwoCornerApproximation]

example : TwoCornerApproximation (1 : ℂ) 0 (star Complex.I) 1 0 1 1 :=
  scalarPair.swap

example :
    let f := CStarMatrix.cornerEmbedding (A := ℂ) (1 : Fin 2)
    TwoCornerApproximation (f 0) (f 1) (f Complex.I) (f 0) (f 1) 1 1 :=
  (twoCornerApproximation_cornerEmbedding_iff (1 : Fin 2) _ _ _ _ _ _ _).mpr scalarPair

-- The cross norm is exactly one, so a strict bound of one fails.
example : ¬TwoCornerApproximation (1 : ℂ) 1 Complex.I 1 1 1 1 := by
  simp [TwoCornerApproximation]

-- At a = b = c = 1, both diagonal estimates force the cross norm above 1/2.
example : ¬IsStronglyPurelyInfinite ℂ := by
  intro h
  obtain ⟨s, t, hs, ht, hst⟩ := isStronglyPurelyInfinite_iff_single_tolerance.mp h
    1 1 1 zero_le_one zero_le_one (1 / 2) (by norm_num)
  have lower (x : ℂ) (hx : ‖star x * 1 * x - 1‖ < 1 / 2) : 1 / 2 < ‖x‖ * ‖x‖ := by
    have h' := norm_sub_norm_le (1 : ℂ) (star x * 1 * x)
    rw [norm_sub_rev] at h'
    have bound := h'.trans_lt hx
    rw [norm_one, mul_one, norm_mul, norm_star] at bound
    linarith
  rw [mul_one, norm_mul, norm_star] at hst
  rcases le_total ‖s‖ ‖t‖ with hle | hle
  · exact (lower s hs).not_ge ((mul_le_mul_of_nonneg_left hle (norm_nonneg s)).trans hst.le)
  · exact (lower t ht).not_ge ((mul_le_mul_of_nonneg_right hle (norm_nonneg t)).trans hst.le)

example : IsStronglyPurelyInfinite (CStarMatrix (Fin 0) (Fin 0) ℂ) := by
  apply isStronglyPurelyInfinite_iff_independent_tolerances.mpr
  intro a b c _ _ ε τ hε hτ
  have hz (x : CStarMatrix (Fin 0) (Fin 0) ℂ) : x = 0 :=
    CStarMatrix.ext fun i => Fin.elim0 i
  exact ⟨0, 0, by simp [TwoCornerApproximation, hz a, hz b, hε, hτ]⟩

end CStarAlgebra
