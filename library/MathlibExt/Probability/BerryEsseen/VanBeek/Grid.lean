/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseen.VanBeek.Envelope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reduction to an estimate on a finite grid

For standardized input of third absolute moment `β` and sample size
`n > 0` with `δ = β/√n ≤ 7/10`, it suffices to bound the grid sum of
the envelope by `0.9 N + C` for all positive grid orders `N`. Here
`C` can depend on `δ`. The Gaussian term and the normalization of
the Fourier coefficients then give the desired coefficient.
-/

@[expose] public noncomputable section

namespace BerryEsseen.VanBeek

open MeasureTheory ProbabilityTheory BerryEsseenModel
open scoped Real

/-- For the given ratio, the envelope sums over all positive grid
orders are at most `0.9 N` plus an order-independent constant. -/
def GridBound (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 0 < N →
    (∑ k ∈ Finset.Ico 1 N, envelope δ (k / (N : ℝ))) ≤ N * (9 / 10) + C

/-- The standard Gaussian density at zero is at most `2/5`, by
`Real.pi_gt_d2`. -/
theorem density_max_bound : (√(2 * π))⁻¹ ≤ 2 / 5 := by
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  have hs : 5 / 2 ≤ √(2 * π) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.pi_gt_d2])
  linarith

private theorem constants {δ : ℝ} (hd : 0 < δ) :
    δ / π * (9 / 10) + (√(2 * π))⁻¹ * (π / (5 / (2 * δ))) ≤ 7975 / 10000 * δ := by
  calc
    _ ≤ δ / (314 / 100) * (9 / 10) + 2 / 5 * ((3142 / 1000) / (5 / (2 * δ))) := by
      gcongr
      · linarith [Real.pi_gt_d2]
      · exact density_max_bound
      linarith [Real.pi_lt_d4]
    _ ≤ _ := by rw [div_div_eq_mul_div]; linarith

private theorem mesh_error {μ : Measure ℝ} (h : IsStandardizedLaw μ)
    {n : ℕ+} {δ : ℝ} (hd : δ = thirdMoment μ / √(n.val : ℝ)) (hd' : δ ≤ 7 / 10)
    {N : ℕ} (hn : 0 < N) :
    fourierError (normalizedLaw μ n) (5 / (2 * δ)) N ≤
      δ / (π * N) * ∑ k ∈ Finset.Ico 1 N, envelope δ (k / (N : ℝ)) := by
  have hδ : 0 < δ := by
    rw [hd]
    have := thirdMoment_positive h
    have := n.property
    positivity
  rw [fourierError, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨hk, hk'⟩ := Finset.mem_Ico.mp hk
  have hk₀ : 0 < k := hk
  have hs := scaled_error_le h hd hd' (by positivity : 0 < (k : ℝ) / N)
    ((div_lt_one (by positivity : 0 < (N : ℝ))).mpr (by exact_mod_cast hk'))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ δ / (π * N)))
  rw [← coeff_modulus hk₀ hk']
  field_simp

/-- For a standardized law, a positive sample size and
`δ = β/√n ≤ 7/10`, the finite grid bound at `δ` implies a Kolmogorov
error of at most `0.7975 δ`, by `smoothing` and
`BerryEsseenModel.error_le_iff`. -/
theorem error_of_grid {μ : Measure ℝ} (h : IsStandardizedLaw μ) {n : ℕ+} {δ : ℝ}
    (hd : δ = thirdMoment μ / √(n.val : ℝ)) (hd' : δ ≤ 7 / 10) (hg : GridBound δ) :
    kolmogorovError μ n ≤ 7975 / 10000 * δ := by
  let := normalizedLaw_probability h n
  have hδ : 0 < δ := by
    rw [hd]
    have := thirdMoment_positive h
    have := n.property
    positivity
  obtain ⟨C, hC⟩ := hg
  rw [error_le_iff]
  intro x
  refine (smoothing (μ := normalizedLaw μ n) (B := δ / π * (9 / 10)) (C := δ / π * C)
    (by positivity : 0 < 5 / (2 * δ)) ?_ x).trans (constants hδ)
  intro N hn
  refine (mesh_error h hd hd' hn).trans ((mul_le_mul_of_nonneg_left (hC N hn)
    (by positivity : 0 ≤ δ / (π * N))).trans_eq ?_)
  field_simp

end BerryEsseen.VanBeek
