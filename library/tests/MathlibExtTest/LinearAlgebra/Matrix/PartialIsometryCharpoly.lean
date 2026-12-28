/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PartialIsometryCharpoly

open Matrix Polynomial

namespace MathlibExtTest.LinearAlgebra.Matrix.PartialIsometryCharpoly

private abbrev Realized (n : ℕ) (p : ℂ[X]) :=
  ∃ A : Matrix (Fin n) (Fin n) ℂ, A * Aᴴ * A = A ∧ A ∉ unitaryGroup (Fin n) ℂ ∧ A.charpoly = p

-- Repeated roots at zero and on the boundary of the disk, in the prescribed dimension.
example : Realized 4 (X ^ 2 * (X - C Complex.I) ^ 2) := by
  have hm : (X ^ 2 * (X - C Complex.I) ^ 2).Monic :=
    (monic_X.pow _).mul ((monic_X_sub_C _).pow _)
  apply (exists_nonunitary_partialIsometry_charpoly_iff (by decide : 0 < 4) _ hm ?_).mpr
  · refine ⟨by simp, ?_⟩
    intro z hz
    have eq : z = 0 ∨ z = Complex.I := by simpa [IsRoot.def, sub_eq_zero] using hz
    rcases eq with rfl | rfl <;> simp
  · rw [natDegree_mul (monic_X.pow 2).ne_zero ((monic_X_sub_C _).pow 2).ne_zero]
    simp [natDegree_pow]

-- Having the zero root is not enough: 2 lies outside the closed disk.
example : ¬ Realized 2 (X * (X - C (2 : ℂ))) := by
  intro ha
  have hm : (X * (X - C (2 : ℂ))).Monic := monic_X.mul (monic_X_sub_C _)
  have hd : (X * (X - C (2 : ℂ))).natDegree = 2 := by
    rw [natDegree_mul monic_X.ne_zero (monic_X_sub_C _).ne_zero]; simp
  have h := ((exists_nonunitary_partialIsometry_charpoly_iff (by decide) _ hm hd).mp ha).2 2
    (by simp [IsRoot.def])
  norm_num at h

-- All roots may be on the circle for a unitary, but the missing zero rules out nonunitarity.
example : ¬ Realized 1 (X - C (1 : ℂ)) := by
  intro ha
  have h := ((exists_nonunitary_partialIsometry_charpoly_iff (by decide) _ (monic_X_sub_C _)
    (natDegree_X_sub_C _)).mp ha).1
  norm_num at h

end MathlibExtTest.LinearAlgebra.Matrix.PartialIsometryCharpoly
