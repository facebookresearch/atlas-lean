/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.BilinearForm.SymmetricAlternating
public import Mathlib.LinearAlgebra.Projection

namespace MathlibExtTest.LinearAlgebra.BilinearForm.SymmetricAlternating

open LinearMap.BilinForm
open LinearMap (BilinForm)

-- The coordinate product on the rational plane splits into a symmetric and an alternating form.
example : ∃ S A : BilinForm ℚ (ℚ × ℚ), S.IsSymm ∧ A.IsAlt ∧
    S + A = linMulLin (.fst ℚ ℚ ℚ) (.snd ℚ ℚ ℚ) := by
  let _ := invertibleOfNonzero (two_ne_zero : (2 : ℚ) ≠ 0)
  obtain ⟨S, A, h, _⟩ := Submodule.existsUnique_add_of_isCompl
    (isCompl_symmetric_alternating ℚ (ℚ × ℚ)) (linMulLin (.fst ℚ ℚ ℚ) (.snd ℚ ℚ ℚ))
  exact ⟨S, A, isSymm_iff_flip.mpr S.property, LinearMap.BilinMap.toQuadraticMap_eq_zero.mp
    A.property, h⟩

-- A symmetric form that vanishes on the diagonal is zero, even in infinite dimension.
example (B : BilinForm ℚ (ℕ → ℚ)) (hS : B.IsSymm) (hA : ∀ x, B x x = 0) : B = 0 := by
  let _ := invertibleOfNonzero (two_ne_zero : (2 : ℚ) ≠ 0)
  exact Submodule.disjoint_def.mp (isCompl_symmetric_alternating ℚ (ℕ → ℚ)).disjoint B
    (isSymm_iff_flip.mp hS) (LinearMap.BilinMap.toQuadraticMap_eq_zero.mpr hA)

end MathlibExtTest.LinearAlgebra.BilinearForm.SymmetricAlternating
