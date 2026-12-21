/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.NormalSquareSingularValues
import MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation

open Module LinearMap
open MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation

noncomputable section

-- Multiplication by 2i is normal and not self-adjoint. Its square has leading singular value
-- four; the next singular value is zero because the complex domain is a line.
example : let T : End ℂ ℂ := (2 * Complex.I) • 1
    adjoint T ≠ T ∧ (T ^ 2).singularValues 0 = 4 ∧ (T ^ 2).singularValues 1 = 0 := by
  intro T
  have ha : adjoint T = (-2 * Complex.I) • (1 : End ℂ ℂ) := by
    simp [T, map_smulₛₗ, mul_neg, map_ofNat]
  have hn : IsStarNormal T := by
    constructor
    change Commute (adjoint T) T
    rw [ha]; exact ((Commute.one_left _).smul_left _).smul_right _
  have hnorm : T.singularValues 0 = 2 := by
    rw [← opNorm_eq_singularValues_zero]
    change ‖(2 * Complex.I) • (1 : ℂ →L[ℂ] ℂ)‖ = 2
    simp [norm_smul]
  refine ⟨?_, ?_, (T ^ 2).singularValues_of_finrank_le (by simp)⟩
  · intro h
    have q := congrArg (fun f : End ℂ ℂ => (f 1).im) (ha.symm.trans h)
    norm_num [T, smul_eq_mul] at q
  · rw [singularValues_sq_of_isStarNormal T hn, hnorm]; norm_num

-- Both positions in the repeated singular spectrum of a real orthogonal plane map survive.
example (U : unitary (End ℝ (EuclideanSpace ℝ (Fin 2)))) :
    let T : End ℝ (EuclideanSpace ℝ (Fin 2)) := U
    ∀ j : Fin 2, (T ^ 2).singularValues j = 1 := by
  intro T j
  have hT : IsStarNormal T := ⟨U.property.1.trans U.property.2.symm⟩
  have gram : adjoint T ∘ₗ T = 1 := U.property.1
  obtain ⟨v, hv, hne⟩ := (T.hasEigenvalue_adjoint_comp_self_sq_singularValues
    (show j.val < finrank ℝ (EuclideanSpace ℝ (Fin 2)) by simpa using j.isLt)).exists_hasEigenvector
  have h := Module.End.mem_eigenspace_iff.mp hv
  rw [gram, one_apply_eq_self] at h
  rw [singularValues_sq_of_isStarNormal T hT]
  apply smul_left_injective ℝ hne
  simpa only [one_smul, RCLike.ofReal_real_eq_id, id_eq] using h.symm

-- The real-plane witness actually fails normality and violates the squaring rule at index zero.
example : ∃ N : End ℝ (EuclideanSpace ℝ (Fin 2)), ¬ IsStarNormal N ∧
    (N ^ 2).singularValues 0 ≠ N.singularValues 0 ^ 2 := by
  obtain ⟨N, _, hN, hsq⟩ := exists_square_zero_singularValues_zero_eq_one
  have hne : (N ^ 2).singularValues 0 ≠ N.singularValues 0 ^ 2 := by simp [hN, hsq]
  exact ⟨N, fun h => hne (singularValues_sq_of_isStarNormal N h 0), hne⟩
