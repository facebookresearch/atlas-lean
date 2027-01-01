/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.InnerProductSpace.Basic
import MathlibExt.LinearAlgebra.SesquilinearForm.DiagonalParallelogram

namespace MathlibExtTest.LinearAlgebra.SesquilinearForm.DiagonalParallelogram

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

-- Taking `u = v` relates the diagonal at `2 • u` to the diagonal at `u`, with no symmetry used.
example (s : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (u : V) : s (u + u) (u + u) = 4 * s u u := by
  have h := s.sesquilinear_parallelogram u u
  simp only [sub_self, map_zero, add_zero] at h
  rw [h]
  ring

-- No Hermitian symmetry is assumed: `i` times the standard form `conj z * w` on `ℂ` has the
-- non-real diagonal value `i` at `1`, and the law applies to it.
example : (Complex.I • innerₛₗ ℂ : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ) 1 1 = Complex.I := by
  simp

example (u v : ℂ) :
    (Complex.I • innerₛₗ ℂ : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ) (u + v) (u + v)
        + (Complex.I • innerₛₗ ℂ : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ) (u - v) (u - v) =
      2 * (Complex.I • innerₛₗ ℂ : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ) u u
        + 2 * (Complex.I • innerₛₗ ℂ : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ) v v :=
  LinearMap.sesquilinear_parallelogram _ u v

end MathlibExtTest.LinearAlgebra.SesquilinearForm.DiagonalParallelogram
