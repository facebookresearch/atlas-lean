/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.LazardPolynomiality

/-! # Tests for graded polynomiality of the Lazard ring -/

namespace MathlibExtTest.Topology.LazardPolynomiality

open LazardRing MvPolynomial

example :
    ∃ e : MvPolynomial ℕ ℤ ≃ₐ[ℤ] LazardRing.Ring,
      e (X 0 * X 1) ∈ weightPiece 3 ∧ e (X 0 * X 1) ∉ weightPiece 2 := by
  obtain ⟨e, he⟩ := gradedPolynomiality
  have hh : IsWeightedHomogeneous (fun n : ℕ => n + 1) (X 0 * X 1 : MvPolynomial ℕ ℤ) 3 :=
    (isWeightedHomogeneous_X ℤ (fun n : ℕ => n + 1) 0).mul
      (isWeightedHomogeneous_X ℤ (fun n : ℕ => n + 1) 1)
  have hn : (X 0 * X 1 : MvPolynomial ℕ ℤ) ≠ 0 := mul_ne_zero (X_ne_zero _) (X_ne_zero _)
  refine ⟨e, (he 3 _).mp hh, fun h => ?_⟩
  have hw := hh.inj_right hn ((he 2 _).mpr h)
  omega

example :
    ∃ e : MvPolynomial ℕ ℤ ≃ₐ[ℤ] LazardRing.Ring,
      IsWeightedHomogeneous (fun n : ℕ => n + 1) (e.symm (generator (0, 0) ^ 2)) 2 ∧
        e.symm (generator (0, 0) ^ 2) ≠ 0 := by
  obtain ⟨e, he⟩ := gradedPolynomiality
  have hgen : generator (0, 0) ^ 2 ∈ weightPiece 2 := by
    refine ⟨X (0, 0) ^ 2, (isWeightedHomogeneous_X ℤ weight (0, 0)).pow 2, ?_⟩
    rw [map_pow]
    rfl
  refine ⟨e, (he 2 _).mpr (by simpa only [AlgEquiv.apply_symm_apply] using hgen), fun h => ?_⟩
  have hzero : generator (0, 0) ^ 2 = 0 := by
    simpa only [AlgEquiv.apply_symm_apply, map_zero] using congrArg e h
  let f := classify (FormalGroup.𝔾ₘ (R := ℤ))
  have hf : f (generator (0, 0)) = 1 := by
    dsimp only [f]
    rw [classify_generator]
    simp +decide [mixedCoeff, FormalGroup.𝔾ₘ, MvPowerSeries.X,
      MvPowerSeries.monomial_mul_monomial, MvPowerSeries.coeff_monomial]
  have heq := congrArg f hzero
  simp only [map_pow, hf, one_pow, map_zero, one_ne_zero] at heq

end MathlibExtTest.Topology.LazardPolynomiality
