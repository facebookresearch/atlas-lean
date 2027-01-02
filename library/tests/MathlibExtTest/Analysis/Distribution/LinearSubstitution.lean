/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Distribution.LinearSubstitution

open TopologicalSpace
open scoped Distributions
open MathlibExt.Analysis.Distribution.LinearSubstitution

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

-- The pairing with a test function is `u` applied to the scalar-normalized pullback.
example (A : E ≃L[ℝ] E) (u : 𝓓((⊤ : Opens E), ℂ) →L[ℂ] ℂ) (φ : 𝓓((⊤ : Opens E), ℂ)) :
    linearSubstitution A u φ =
      u (TestFunction.affineScaleCLM |LinearMap.det (A : E →ₗ[ℝ] E)|⁻¹ A.symm 0 φ) :=
  rfl

-- The page's formula: `⟨u(A·), φ⟩ = |det A|⁻¹ ⟨u, x ↦ φ(A⁻¹ x)⟩`.
example (A : E ≃L[ℝ] E) (u : 𝓓((⊤ : Opens E), ℂ) →L[ℂ] ℂ) (φ : 𝓓((⊤ : Opens E), ℂ)) :
    linearSubstitution A u φ =
      ((|LinearMap.det (A : E →ₗ[ℝ] E)|⁻¹ : ℝ) : ℂ) *
        u (TestFunction.affinePrecompCLM A.symm 0 φ) := by
  have h : TestFunction.affineScaleCLM |LinearMap.det (A : E →ₗ[ℝ] E)|⁻¹ A.symm 0 φ =
      ((|LinearMap.det (A : E →ₗ[ℝ] E)|⁻¹ : ℝ) : ℂ) • TestFunction.affinePrecompCLM A.symm 0 φ := by
    ext x
    simp [TestFunction.affineScaleCLM_apply, TestFunction.affinePrecompCLM_apply, Complex.real_smul]
  change u (TestFunction.affineScaleCLM |LinearMap.det (A : E →ₗ[ℝ] E)|⁻¹ A.symm 0 φ) = _
  rw [h, map_smul, smul_eq_mul]

-- Substituting the identity map gives back the distribution.
example (u : 𝓓((⊤ : Opens E), ℂ) →L[ℂ] ℂ) :
    linearSubstitution (ContinuousLinearEquiv.refl ℝ E) u = u := by
  have hdet : LinearMap.det ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →ₗ[ℝ] E) = 1 :=
    LinearMap.det_id
  ext φ
  change u _ = u φ
  congr 1
  ext x
  simp [TestFunction.affineScaleCLM_apply, hdet]
