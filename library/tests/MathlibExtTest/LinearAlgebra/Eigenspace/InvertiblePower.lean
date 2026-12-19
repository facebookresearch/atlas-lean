/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.LinearAlgebra.Eigenspace.InvertiblePower

namespace MathlibExtTest.LinearAlgebra.Eigenspace.InvertiblePower

open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

-- Over ℂ the scalar condition on the exponent is just positivity.
example (T : End ℂ V) (hu : IsUnit T) {k : ℕ} (hk : 0 < k)
    (h : ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (μ : Fin (finrank ℂ V) → ℂ),
      ∀ i, T.HasEigenvector (μ i) (b i)) :
    ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (μ : Fin (finrank ℂ V) → ℂ),
      ∀ i, (T ^ k).HasEigenvector (μ i) (b i) :=
  (T.exists_eigenbasis_iff_pow_of_isUnit hu (Nat.cast_ne_zero.mpr hk.ne')).mp h

-- An involution admits an eigenbasis even though squaring can merge different eigenvalues.
example (T : End ℂ V) (h : T ^ 2 = 1) :
    ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (μ : Fin (finrank ℂ V) → ℂ),
      ∀ i, T.HasEigenvector (μ i) (b i) := by
  have hu : IsUnit T := IsUnit.of_mul_eq_one T (by simpa only [pow_two] using h)
  apply (T.exists_eigenbasis_iff_pow_of_isUnit hu (k := 2) (by norm_num)).mpr
  rw [h]
  refine ⟨finBasis ℂ V, fun _ ↦ 1, fun i ↦ ⟨?_, (finBasis ℂ V).ne_zero i⟩⟩
  simp

end MathlibExtTest.LinearAlgebra.Eigenspace.InvertiblePower
