/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.NetworkDeconvolution
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the network deconvolution closed form

The direct matrix `(1 / 2) • 1` on two variables has spectral radius `1 / 2`, and its observed
matrix is `∑_{k ≥ 1} 2⁻ᵏ • 1 = 1`.
-/

open Domains.Biology.ComputationalBiology.NetworkDeconvolution Matrix Filter

private noncomputable abbrev G₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1

private theorem spectralRadius_G₀ : spectralRadius ℂ (G₀.map (algebraMap ℝ ℂ)) < 1 := by
  rw [spectralRadius, quasispectrum_eq_spectrum_union_zero, spectrum_smul_one, iSup_union,
    iSup_singleton, iSup_singleton, eNorm_eq_nnNorm, eNorm_eq_nnNorm, nnNorm_zero,
    ENNReal.coe_zero, max_eq_left zero_le]
  have : ‖((1 / 2 : ℝ) : ℂ)‖₊ = 1 / 2 := by
    ext
    simp
  rw [this]
  norm_num

private theorem inv_one_sub_G₀ : (1 - G₀)⁻¹ = (2 : ℝ) • 1 := by
  refine inv_eq_right_inv ?_
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  norm_num [two_smul]

/-- Non-vacuity: `G_dir = (1 / 2) • 1` satisfies the hypothesis, the series converges, and its
sum `G_dir (1 - G_dir)⁻¹` is `G_obs = 1`. -/
private theorem tsum_G₀ : ∑' k, G₀ ^ (k + 1) = 1 := by
  obtain ⟨-, -, h, -⟩ := network_deconvolution_closed_form G₀ spectralRadius_G₀
  rw [h, inv_one_sub_G₀, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  norm_num

/-- The inverse formula recovers `G_dir = G_obs (1 + G_obs)⁻¹ = 1 * (1 + 1)⁻¹`. -/
example : G₀ = 1 * (1 + 1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := by
  obtain ⟨-, -, -, -, h, -⟩ := network_deconvolution_closed_form G₀ spectralRadius_G₀
  simpa only [tsum_G₀] using h

/-- The diagonalization `G_obs = 1 = 1 * diagonal 1 * 1⁻¹` over `ℂ`. -/
private theorem map_tsum_G₀ :
    (∑' k, G₀ ^ (k + 1)).map (algebraMap ℝ ℂ) = 1 * diagonal (fun _ ↦ 1) * 1⁻¹ := by
  rw [tsum_G₀, diagonal_one, inv_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- The eigenvalue filter: from `G_obs = 1 * diagonal 1 * 1⁻¹`, `G_dir` is the diagonal matrix of
`λ_dir = 1 / (1 + 1)`. -/
example : G₀.map (algebraMap ℝ ℂ) = diagonal fun _ ↦ (1 : ℂ) / (1 + 1) := by
  obtain ⟨-, -, -, -, -, h, -⟩ := network_deconvolution_closed_form G₀ spectralRadius_G₀
  obtain ⟨-, h2, -⟩ := h 1 (fun _ ↦ 1) isUnit_one map_tsum_G₀
  simpa using h2

/-- The remaining clauses on `G₀`: the series of the powers `G₀ ^ (k + 1)` is summable,
`1 - G_dir` and `1 + G_obs = 1 + 1` are invertible, and for the diagonalization of `G_obs` with
`λ_obs = 1`, `1 + λ_obs ≠ 0` and `λ_obs = λ_dir / (1 - λ_dir)` with `λ_dir = 1 / (1 + 1)`. -/
example : Summable (fun k ↦ G₀ ^ (k + 1)) ∧ IsUnit (1 - G₀) ∧
    IsUnit (1 + 1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ∀ _ : Fin 2, (1 : ℂ) + 1 ≠ 0 ∧ (1 : ℂ) = 1 / (1 + 1) / (1 - 1 / (1 + 1)) := by
  obtain ⟨hs, hu, -, hu1, -, h, -⟩ := network_deconvolution_closed_form G₀ spectralRadius_G₀
  obtain ⟨hne, -, hinv⟩ := h 1 (fun _ ↦ 1) isUnit_one map_tsum_G₀
  exact ⟨hs, hu, tsum_G₀ ▸ hu1, fun i ↦ ⟨hne i, hinv i⟩⟩

/-- A symmetric observed matrix has a real orthogonal diagonalization, which carries over to
`G_dir`. -/
example : ∃ U ∈ orthogonalGroup (Fin 2) ℝ, ∃ d : Fin 2 → ℝ,
    (1 : Matrix (Fin 2) (Fin 2) ℝ) = U * diagonal d * U⁻¹ ∧
      G₀ = U * diagonal (fun i ↦ d i / (1 + d i)) * U⁻¹ ∧
      ∀ i, (-1 < d i / (1 + d i) ∧ d i / (1 + d i) < 1 ↔ -1 / 2 < d i) := by
  obtain ⟨-, -, -, -, -, -, h⟩ := network_deconvolution_closed_form G₀ spectralRadius_G₀
  obtain ⟨U, hU, d, h1, h2, h3⟩ := h (by rw [tsum_G₀]; exact isSymm_one)
  exact ⟨U, hU, d, tsum_G₀ ▸ h1, h2, h3⟩

/-! ### The hypothesis needs the complex eigenvalues

The matrix `2 • (rotation by a quarter turn)` has the complex eigenvalues `± 2 i` and no real
one, so its spectral radius over `ℝ` is `0`, but the series of its powers diverges, as
`G ^ 2 = -4 • 1`. -/

private abbrev R₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -2; 2, 0]

private theorem R₀_sq : R₀ ^ 2 = (-4 : ℝ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals norm_num

/-- The spectral radius over `ℝ`, which sees only real eigenvalues, is `0`. -/
example : spectralRadius ℝ R₀ < 1 := by
  have hspec : spectrum ℝ R₀ = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ hx ?_
    have hx2 : algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) x - R₀ = !![x, 2; -2, x] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [algebraMap_matrix_apply]
    rw [spectrum.mem_resolventSet_iff, hx2, isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      det_fin_two_of]
    nlinarith [sq_nonneg x]
  rw [spectralRadius, quasispectrum_eq_spectrum_union_zero, hspec, Set.empty_union,
    iSup_singleton, eNorm_zero]
  exact zero_lt_one

/-- But the series of the powers of `R₀` does not converge: its even terms `(-4) ^ m • 1` do not
tend to `0`. -/
example : ¬ Summable fun k ↦ R₀ ^ (k + 1) := by
  intro hs
  have hc : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0 :=
    (continuous_apply 0).comp (continuous_apply 0)
  have ht := (hc.tendsto 0).comp hs.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (Metric.ball_mem_nhds _ one_pos))
  have h := hN (2 * N + 1) (by omega)
  have hpow : R₀ ^ (2 * N + 1 + 1) = (-4 : ℝ) ^ (N + 1) • 1 := by
    rw [show 2 * N + 1 + 1 = 2 * (N + 1) by ring, pow_mul, R₀_sq, smul_pow, one_pow]
  simp only [Function.comp_apply, hpow] at h
  norm_num at h
  exact absurd h (not_lt.2 (one_le_pow₀ (by norm_num)))
