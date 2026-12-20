/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.AdiabaticEvolution
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for quantum adiabatic evolution

The linear interpolation starts at `H₀` and ends at `H₁`. For the zero Hamiltonian on `ℂ²` the
ground-state energy is `0`, a constant unit vector is an adiabatic evolution, and its adiabatic
error is `0`.

Source: S. Jansen, M.-B. Ruskai and R. Seiler, *Bounds for the adiabatic approximation with
applications to quantum computation*, J. Math. Phys. 48 (2007), 102111, Sections I and II.
-/

namespace MathlibExtTest.QuantumInformation.AdiabaticEvolution

open Module.End MetaMathlibExt.QuantumAdiabaticEvolution

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

example (H₀ H₁ : E →L[ℂ] E) : linearInterpolation H₀ H₁ 0 = H₀ := by
  simp [linearInterpolation]

example (H₀ H₁ : E →L[ℂ] E) : linearInterpolation H₀ H₁ 1 = H₁ := by
  simp [linearInterpolation]

/-- The zero Hamiltonian on `ℂ²` has ground-state energy `0`. -/
theorem groundEnergy_zero :
    groundEnergy (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 0 := by
  have h := hasEigenvalue_groundEnergy
    (A := (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
    (by intro x y; simp)
  obtain ⟨v, hv, hv0⟩ := h.exists_hasEigenvector
  rw [mem_eigenspace_iff] at hv
  have hsmul : ((groundEnergy (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
      ℝ) : ℂ) • v = 0 := by
    rw [← hv]
    rfl
  rcases smul_eq_zero.mp hsmul with hc | hc
  · exact_mod_cast hc
  · exact absurd hc hv0

/-- A constant unit vector is an adiabatic evolution for the zero Hamiltonian, with adiabatic
error `0`. -/
example :
    IsAdiabaticEvolution (fun _ => (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
        1 (fun _ => EuclideanSpace.single 0 1) ∧
      adiabaticError (fun _ => (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
        (fun _ => EuclideanSpace.single 0 1) = 0 := by
  have hmem : (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2)) ∈
      groundSpace (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [groundSpace, groundEnergy_zero, mem_eigenspace_iff]
    simp
  refine ⟨⟨one_pos, fun s _ => ?_, hmem, by simp⟩, ?_⟩
  · simpa using hasDerivWithinAt_const s (Set.Icc (0 : ℝ) 1)
      (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2))
  · rw [adiabaticError, groundProjection, Submodule.starProjection_eq_self_iff.mpr hmem, sub_self,
      norm_zero]

end

end MathlibExtTest.QuantumInformation.AdiabaticEvolution
