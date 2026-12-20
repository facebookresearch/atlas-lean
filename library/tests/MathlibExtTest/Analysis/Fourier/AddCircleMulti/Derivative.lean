/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.AddCircleMulti.Derivative

/-!
# Tests for Fourier coefficients of derivatives on the torus
-/

@[expose] public section

open MathlibExt.Analysis.Fourier.AddCircleMulti
open scoped ContDiff

namespace MathlibExtTest.Analysis.Fourier.AddCircleMulti.Derivative

-- The frequency energy and the Sobolev weight on small examples.
example : latticeEnergy (fun _ : Fin 2 ↦ (1 : ℤ)) = 2 := by
  simp [latticeEnergy]

example (m : Fin 2 → ℤ) : sobolevWeight 1 0 m = 1 := by
  simp [sobolevWeight]

example (ρ : ℝ) (m : Fin 2 → ℤ) :
    sobolevWeight ρ 1 m = 1 + ρ * latticeEnergy m := by
  rw [sobolevWeight_succ_eq_one_add]
  simp [sobolevWeight]

-- The weight is not `(1 + x)ˢ`: at `|m| = 1` and `s = 2` it is `3`, not `(1 + 1)² = 4`.
example : sobolevWeight 1 2 (fun _ : Fin 1 ↦ (1 : ℤ)) = 3 := by
  simp [sobolevWeight, latticeEnergy]

example : sobolevWeight 1 2 (fun _ : Fin 1 ↦ (1 : ℤ)) ≠
    (1 + 1 * latticeEnergy (fun _ : Fin 1 ↦ (1 : ℤ))) ^ 2 := by
  simp [sobolevWeight, latticeEnergy]
  norm_num

example (ρ : ℝ) (hρ : 0 ≤ ρ) (s : ℕ) (m : Fin 2 → ℤ) :
    sobolevWeight ρ s m ≤ (1 + ρ * latticeEnergy m) ^ s ∧
      (1 + ρ * latticeEnergy m) ^ s ≤ 2 ^ s * sobolevWeight ρ s m :=
  ⟨sobolevWeight_le_one_add_pow hρ s m, one_add_pow_le_sobolevWeight hρ s m⟩

-- The order-zero iterated derivative is the function itself.
example (Ψ : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : iteratedDirDeriv 0 Ψ ![] x = Ψ x := by
  simp [iteratedDirDeriv]

-- The coordinate derivative rule in direction `0` on the `2`-torus.
example {Ψ : (Fin 2 → ℝ) → ℂ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hsupp : Function.support Ψ ⊆ Set.pi Set.univ (fun _ ↦ Set.Ioo (0 : ℝ) 1)) (m : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (periodize (fun x ↦ fderiv ℝ Ψ x (Pi.single 0 1))) m =
      (2 * (Real.pi : ℂ) * Complex.I * (m 0 : ℂ)) *
        UnitAddTorus.mFourierCoeff (periodize Ψ) m :=
  mFourierCoeff_periodize_fderiv hΨ hsupp 0 m

-- Parseval for the function itself, and the weighted identity at order `1`.
example {Ψ : (Fin 3 → ℝ) → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) :
    HasSum (fun m ↦ ‖UnitAddTorus.mFourierCoeff (periodize Ψ) m‖ ^ 2)
      (∫ x in {x : Fin 3 → ℝ | ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1}, ‖Ψ x‖ ^ 2) := by
  have h := hasSum_sq_mFourierCoeff_periodize hΨ 0 ![]
  simpa [iteratedDirDeriv] using h

example {Ψ : (Fin 2 → ℝ) → ℂ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hsupp : Function.support Ψ ⊆ Set.pi Set.univ (fun _ ↦ Set.Ioo (0 : ℝ) 1)) :
    HasSum (fun m ↦ sobolevWeight ((2 * Real.pi) ^ 2) 1 m *
        ‖UnitAddTorus.mFourierCoeff (periodize Ψ) m‖ ^ 2)
      (∑ k ∈ Finset.range 2, ∑ v : Fin k → Fin 2,
        ∫ x in {x : Fin 2 → ℝ | ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1},
          ‖iteratedDirDeriv k Ψ v x‖ ^ 2) :=
  hasSum_weight_periodize hΨ hsupp 1

-- The weighted tail bound for a square-summable family of coefficients.
example {c : (Fin 2 → ℤ) → ℂ} (hsumm : Summable fun m ↦ sobolevWeight 1 1 m * ‖c m‖ ^ 2) :
    (∑' m, if (1 : ℝ) < latticeEnergy m then sobolevWeight 1 0 m * ‖c m‖ ^ 2 else 0) ≤
      (1 * 1)⁻¹ * ∑' m, sobolevWeight 1 1 m * ‖c m‖ ^ 2 :=
  sobolevWeight_tsum_tail_le one_pos one_pos hsumm

end MathlibExtTest.Analysis.Fourier.AddCircleMulti.Derivative
