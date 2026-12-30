/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.InnerProductSpace.Basic
import MathlibExt.LinearAlgebra.SesquilinearForm.DiagonalPolarization

namespace MathlibExtTest.LinearAlgebra.SesquilinearForm.DiagonalPolarization

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

-- A sesquilinear form that vanishes on the diagonal vanishes everywhere: four times each value is
-- a combination of diagonal values.
example (s : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (h : ∀ x, s x x = 0) (u v : V) : s u v = 0 := by
  have h4 := s.sesquilinear_polarization u v
  simp only [h, sub_zero, mul_zero, add_zero] at h4
  exact (mul_eq_zero.mp h4).resolve_left (by norm_num)

-- No Hermitian symmetry is assumed: `i` times the standard form `conj z * w` on `ℂ` has the
-- non-real diagonal value `i` at `1`, and the identity applies to it.
example : (Complex.I • innerₛₗ ℂ : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ) 1 1 = Complex.I := by
  simp

example (u v : ℂ) :
    4 * (Complex.I • innerₛₗ ℂ : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ) u v =
      (Complex.I • innerₛₗ ℂ : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ) (u + v) (u + v)
        - (Complex.I • innerₛₗ ℂ : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ) (u - v) (u - v)
        + Complex.I * (Complex.I • innerₛₗ ℂ : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ)
            (u - Complex.I • v) (u - Complex.I • v)
        - Complex.I * (Complex.I • innerₛₗ ℂ : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ)
            (u + Complex.I • v) (u + Complex.I • v) :=
  LinearMap.sesquilinear_polarization _ u v

end MathlibExtTest.LinearAlgebra.SesquilinearForm.DiagonalPolarization
