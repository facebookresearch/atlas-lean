/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Perm
import MathlibExt.GroupTheory.ClassSumBasis

/-! The transposition class in the symmetric group on three symbols. -/

namespace ClassSumBasisTest

open MonoidAlgebra

private abbrev S3 := Equiv.Perm (Fin 3)
private def s : S3 := Equiv.swap 0 1
private def g : S3 := Equiv.swap 0 1 * Equiv.swap 1 2
private def t : S3 := g * s * g⁻¹

private theorem s_ne_t : s ≠ t := by decide
private theorem one_ne_s : (1 : S3) ≠ s := by decide

-- The class-sum vector includes a distinct conjugate, not just the chosen representative.
example : (classSumBasis ℚ S3 (ConjClasses.mk s) : MonoidAlgebra ℚ S3).coeff t = 1 := by
  have hc : ConjClasses.mk t = ConjClasses.mk s :=
    (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, rfl⟩)).symm
  simp [classSumBasis_coeff, hc]

-- It does not include the identity, which is in a different class.
example : (classSumBasis ℚ S3 (ConjClasses.mk s) : MonoidAlgebra ℚ S3).coeff 1 = 0 := by
  have h : ConjClasses.mk (1 : S3) ≠ ConjClasses.mk s := by
    intro hc
    obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hc)
    exact one_ne_s (by simpa using hu)
  simp [classSumBasis_coeff, h]

-- The individual transposition is not central: its conjugate has a different coefficient.
example : single s (1 : ℚ) ∉ Subalgebra.center ℚ (MonoidAlgebra ℚ S3) := by
  classical
  intro h
  have hc := (mem_center_iff_isClassFunction _).mp h s g
  change (single s (1 : ℚ)).coeff t = (single s (1 : ℚ)).coeff s at hc
  simp [Ne.symm s_ne_t] at hc

end ClassSumBasisTest
