/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.InnerProductSpace.WeylEssentialSpectrum

open Filter Topology
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- The forward theorem produces orthonormal vectors, even for normal operators.
example (T : H →L[ℂ] H) (hT : IsStarNormal T) {z : ℂ} (hz : z ∈ T.essentialSpectrum) :
    ∃ x : ℕ → H, Orthonormal ℂ x ∧
      Tendsto (fun n => ‖(T - z • (1 : H →L[ℂ] H)) (x n)‖) atTop (𝓝 0) :=
  T.exists_orthonormal_approximateEigenvectors_of_mem_essentialSpectrum hT hz

-- The reverse implication does not require normality or self-adjointness.
example (T : H →L[ℂ] H) (z : ℂ) (x : ℕ → H) (hn : ∀ n, ‖x n‖ = 1)
    (ha : Tendsto (fun n => ‖(T - z • (1 : H →L[ℂ] H)) (x n)‖) atTop (𝓝 0))
    (hw : ∀ y : H, Tendsto (fun n => ⟪y, x n⟫_ℂ) atTop (𝓝 0)) :
    z ∈ T.essentialSpectrum :=
  T.mem_essentialSpectrum_of_singularSequence z x hn ha hw

-- The finite-dimensional (including zero-dimensional) case needs no nontriviality assumption.
example [FiniteDimensional ℂ H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (z : ℂ) :
    ¬ ∃ x : ℕ → H, (∀ n, ‖x n‖ = 1) ∧
      Tendsto (fun n => ‖(T - z • (1 : H →L[ℂ] H)) (x n)‖) atTop (𝓝 0) ∧
      ∀ y : H, Tendsto (fun n => ⟪y, x n⟫_ℂ) atTop (𝓝 0) := by
  rw [← T.mem_essentialSpectrum_iff_exists_singularSequence hT z]
  let : Subsingleton (CalkinAlgebra ℂ H) := CalkinAlgebra.subsingleton_of_finiteDimensional
  simp [ContinuousLinearMap.essentialSpectrum]

-- Check the public ordering and statements of the two new equivalences.
example (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (z : ℂ) :
    z ∈ T.essentialSpectrum ↔
      ∃ x : ℕ → H, (∀ n, ‖x n‖ = 1) ∧
        Tendsto (fun n => ‖(T - z • (1 : H →L[ℂ] H)) (x n)‖) atTop (𝓝 0) ∧
        ∀ (φ : ℕ → ℕ), StrictMono φ →
          ∀ y : H, ¬ Tendsto (x ∘ φ) atTop (𝓝 y) :=
  (T.mem_essentialSpectrum_tfae hT z).out 1 3

example (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (z : ℂ) :
    z ∈ T.essentialSpectrum ↔ z ∈ spectrum ℂ T ∧
      ¬ (Module.End.HasEigenvalue T.toLinearMap z ∧
        (∃ ε : ℝ, 0 < ε ∧
          ∀ μ : ℂ, μ ∈ spectrum ℂ T → dist μ z < ε → μ = z) ∧
        FiniteDimensional ℂ (Module.End.eigenspace T.toLinearMap z)) :=
  (T.mem_essentialSpectrum_tfae hT z).out 1 4
