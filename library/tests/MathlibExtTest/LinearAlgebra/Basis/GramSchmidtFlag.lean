/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Basis.GramSchmidtFlag

open InnerProductSpace Submodule

namespace MathlibExtTest.LinearAlgebra.Basis.GramSchmidtFlag

-- Two positively normalized orthonormal frames for the same data agree without spanning E.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ} (v w u : Fin m → E)
    (hv : LinearIndependent ℂ v) (hw : Orthonormal ℂ w) (hu : Orthonormal ℂ u)
    (hwf : ∀ i, span ℂ (w '' Set.Iic i) = span ℂ (v '' Set.Iic i))
    (huf : ∀ i, span ℂ (u '' Set.Iic i) = span ℂ (v '' Set.Iic i))
    (hwd : ∀ i, ∃ r : ℝ, 0 < r ∧ inner ℂ (w i) (v i) = (r : ℂ))
    (hud : ∀ i, ∃ r : ℝ, 0 < r ∧ inner ℂ (u i) (v i) = (r : ℂ)) : w = u :=
  ((eq_gramSchmidtNormed_iff v w hv).mpr ⟨hw, hwf, hwd⟩).trans
    ((eq_gramSchmidtNormed_iff v u hv).mpr ⟨hu, huf, hud⟩).symm

-- In the real case the matching coefficient is strictly positive, not just nonzero.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} (v : Fin m → E)
    (hv : LinearIndependent ℝ v) (i : Fin m) : 0 < inner ℝ (gramSchmidtNormed ℝ v i) (v i) := by
  obtain ⟨r, hr, he⟩ := ((eq_gramSchmidtNormed_iff v _ hv).mp rfl).2.2 i
  simpa only [he, RCLike.ofReal_real_eq_id, id_eq] using hr

end MathlibExtTest.LinearAlgebra.Basis.GramSchmidtFlag
