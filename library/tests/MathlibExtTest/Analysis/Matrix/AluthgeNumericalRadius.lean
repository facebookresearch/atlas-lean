/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.AluthgeNumericalRadius
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Matrix MathlibExt.Analysis.InnerProductSpace.NumericalRadius Matrix.Aluthge
open scoped Matrix.Norms.L2Operator MatrixOrder

namespace AluthgeNumericalRadiusTest

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private def J : M := Matrix.single 0 1 1
private def P : M := Matrix.single 1 1 1
private noncomputable abbrev e := toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)

-- The nilpotent shift is its own kernel-matched partial isometry. Its Aluthge transform is
-- zero although the shift is nonzero, and the upper bound is attained at numerical radius 1/2.
example :
    let D := CFC.sqrt (CFC.sqrt (Jᴴ * J))
    D * J * D = 0 ∧ ‖J‖ = 1 ∧ numericalRadius (e J) = 1/2 := by
  have hg : Jᴴ * J = P := by simp [J, P]
  have hjp : J * P = J := by simp [J, P]
  have hp : IsStarProjection P := by
    constructor
    · change P * P = P; simp [P]
    · change Pᴴ = P; simp [P]
  have hp0 : P ≠ 0 := by intro h; have := congrArg (fun A : M ↦ A 1 1) h; norm_num [P] at this
  have hpn : ‖P‖ = 1 := by
    have h := hp.isSelfAdjoint.norm_mul_self
    rw [hp.isIdempotentElem.eq] at h
    nlinarith [norm_pos_iff.mpr hp0]
  have hj : ‖J‖ = 1 := by
    have h := CStarRing.norm_star_mul_self (x := J)
    change ‖Jᴴ * J‖ = ‖J‖ * ‖J‖ at h
    rw [hg, hpn] at h; nlinarith [norm_nonneg J]
  have hroot : CFC.sqrt P = P := CFC.sqrt_unique hp.isIdempotentElem.eq hp.nonneg
  have hpartial : J * Jᴴ * J = J := by rw [mul_assoc, hg, hjp]
  have hpolar : J = J * CFC.sqrt (Jᴴ * J) := by rw [hg, hroot, hjp]
  have hann : P * J * P = 0 := by
    rw [mul_assoc, hjp]
    exact Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
  have h0 : numericalRadius (e (0 : M)) = 0 := by
    apply le_antisymm _ (numericalRadius_nonneg _)
    simpa only [map_zero, norm_zero] using numericalRadius_le_norm (e (0 : M))
  have upper := yamazaki_numericalRadius_le J J hpartial hpolar
  change 2 * numericalRadius (e J) ≤ ‖J‖ + numericalRadius (e (_ * J * _)) at upper
  rw [hg, hroot, hroot, hann, h0, hj] at upper
  have lower := norm_le_two_mul_numericalRadius (e J)
  change ‖J‖ ≤ _ at lower
  refine ⟨by rw [hg, hroot, hroot, hann], hj, ?_⟩
  linarith

-- No invertibility or positive-order hypothesis is needed for polar existence.
example (T : Matrix (Fin 0) (Fin 0) ℂ) : ∃ U : Matrix (Fin 0) (Fin 0) ℂ,
    U * Uᴴ * U = U ∧ T = U * CFC.sqrt (Tᴴ * T) ∧ U.mulVecLin.ker = T.mulVecLin.ker := by
  obtain ⟨U, hU, hT, hker, _⟩ := exists_polar_yamazaki T
  exact ⟨U, hU, hT, hker⟩

end AluthgeNumericalRadiusTest
