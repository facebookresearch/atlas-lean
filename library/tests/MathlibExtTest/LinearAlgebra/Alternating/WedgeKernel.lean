/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Alternating.WedgeKernel

public section

open AlternatingMap LinearMap

namespace MathlibExtTest.LinearAlgebra.Alternating.WedgeKernel

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

-- One form: a `1`-form wedged with `φ ≠ 0` vanishes exactly when it vanishes on `ker φ`.
example {φ : V →ₗ[K] K} (hφ : φ ≠ 0) (ψ : V →ₗ[K] K) :
    (wedgeProd fun _ : Fin 1 ↦ φ).wedgeFin (ofSubsingleton K V K (0 : Fin 1) ψ) = 0 ↔
      ∀ v, φ v = 0 → ψ v = 0 := by
  have h1 : LinearIndependent K fun _ : Fin 1 ↦ φ := linearIndependent_unique_iff.mpr hφ
  rw [wedgeProd_wedgeFin_eq_zero_iff h1]
  constructor
  · intro h v hv
    simpa using congr($h fun _ ↦ ⟨v, by simpa using hv⟩)
  · intro h
    ext v
    exact h _ (by simpa using (v 0).2)

-- No forms: the common kernel is the whole space.
example (φ : Fin 0 → V →ₗ[K] K) (η : V [⋀^Fin 2]→ₗ[K] K) :
    (wedgeProd φ).wedgeFin η = 0 ↔ η = 0 := by
  rw [wedgeProd_wedgeFin_eq_zero_iff linearIndependent_empty_type]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; rfl⟩
  ext v
  exact congr($h fun i ↦ ⟨v i, by simp⟩)

-- The space may be infinite-dimensional: on sequences, `x₀ ∧ x₁ ≠ 0`.
example : (wedgeProd fun _ : Fin 1 ↦ (proj 0 : (ℕ → ℚ) →ₗ[ℚ] ℚ)).wedgeFin
    (ofSubsingleton ℚ (ℕ → ℚ) ℚ (0 : Fin 1) (proj 1)) ≠ 0 := by
  have h0 : (proj 0 : (ℕ → ℚ) →ₗ[ℚ] ℚ) ≠ 0 := fun h ↦ by
    simpa using congr($h (Pi.single 0 1))
  have h1 : LinearIndependent ℚ fun _ : Fin 1 ↦ (proj 0 : (ℕ → ℚ) →ₗ[ℚ] ℚ) :=
    linearIndependent_unique_iff.mpr h0
  rw [Ne, wedgeProd_wedgeFin_eq_zero_iff h1]
  intro h
  simpa using congr($h fun _ ↦ ⟨Pi.single 1 1, by simp⟩)

end MathlibExtTest.LinearAlgebra.Alternating.WedgeKernel
