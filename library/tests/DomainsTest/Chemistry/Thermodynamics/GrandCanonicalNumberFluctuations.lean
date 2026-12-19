/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Thermodynamics.GrandCanonicalNumberFluctuations
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Checks for grand-canonical particle-number fluctuations

Apply the theorem to the classical ideal gas with unit `k, T, V` and one-particle partition
function `1`, on all chemical potentials, and read off its Poisson mean and variance at `μ = 0`.
-/

@[expose] public section

namespace Domains.Chemistry.Thermodynamics.GrandCanonicalNumberFluctuations

-- The ideal-gas weights `exp (μ N) / N!` are summable at every chemical potential.
private theorem idealGas_summable (μ : ℝ) :
    Summable fun N : ℕ => Real.exp (μ * N / (1 * 1)) * (1 ^ N / (N.factorial : ℝ)) := by
  convert Real.summable_pow_div_factorial (Real.exp μ) using 1
  ext N
  rw [← Real.exp_nat_mul, one_pow, mul_one_div]
  congr 2
  ring

-- At `μ = 0`, the unit ideal gas has mean and variance `1` and compressibility `1`.
private theorem idealGas_unit_moments :
    let Q : ℕ → ℝ := fun N => 1 ^ N / (N.factorial : ℝ)
    let Ξ : ℝ → ℝ := fun μ => ∑' N : ℕ, Real.exp (μ * N / (1 * 1)) * Q N
    let P : ℝ → ℕ → ℝ := fun μ N => Real.exp (μ * N / (1 * 1)) * Q N / Ξ μ
    let mean : ℝ → ℝ := fun μ => ∑' N : ℕ, (N : ℝ) * P μ N
    let var : ℝ → ℝ := fun μ => ∑' N : ℕ, (N : ℝ) ^ 2 * P μ N - mean μ ^ 2
    let p : ℝ → ℝ := fun μ => 1 * 1 / 1 * Real.log (Ξ μ)
    let n : ℝ → ℝ := fun μ => mean μ / 1
    let κ : ℝ → ℝ := fun μ => 1 / n μ * (deriv n μ / deriv p μ)
    mean 0 = 1 ∧ var 0 = 1 ∧ κ 0 = 1 := by
  intro Q Ξ P mean var p n κ
  have h := (grandCanonical_numberVariance_eq_compressibility one_pos one_pos one_pos Q
    (by simp [Q]) (fun N => by positivity) ⟨1, le_rfl, by simp [Q]⟩ isOpen_univ
    (fun μ _ => idealGas_summable μ) Ξ (fun _ => rfl) P (fun _ _ => rfl) mean (fun _ => rfl)
    var (fun _ => rfl) p n κ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).2 0 trivial
  obtain ⟨-, -, -, -, hgas⟩ := h
  obtain ⟨-, hmean, hvar, hκ⟩ := hgas 1 one_pos fun N => rfl
  have hm : mean 0 = 1 := by simpa using hmean
  refine ⟨hm, by rw [hvar, hm], ?_⟩
  rw [hκ]
  simp [n, hm]

end Domains.Chemistry.Thermodynamics.GrandCanonicalNumberFluctuations
