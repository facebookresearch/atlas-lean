/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.CovarianceBandingRate

/-! # Tests for `MathlibExt.Probability.Statistics.CovarianceBandingRate` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open scoped ENNReal Matrix.Norms.L2Operator

open MathlibExt.Probability.Statistics.CovarianceBanding
open MathlibExt.Probability.Statistics.CovarianceBandingWanted
open MathlibExt.Probability.Statistics.PCA (center)

namespace MathlibExtTest.Probability.Statistics.CovarianceBandingRate

/-- The identity matrix lies in the bandable class `U(1, α, C)` in every dimension when `C ≥ 0`:
its quadratic form is `x ⬝ᵥ x` and it has no entry off the diagonal. -/
theorem one_mem_bandableClass (p : ℕ) (α : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    (1 : Matrix (Fin p) (Fin p) ℝ) ∈ bandableClass 1 α C := by
  refine ⟨Matrix.transpose_one, fun x => by simp, fun k hk j => ?_⟩
  have h0 : ∑ i ∈ univ.filter (fun i : Fin p => k < ((i : ℤ) - j).natAbs),
      |(1 : Matrix (Fin p) (Fin p) ℝ) i j| = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and] at hi
    have hij : i ≠ j := by
      rintro rfl
      simp at hi
    simp [Matrix.one_apply_ne hij]
  rw [h0]
  positivity

/-- The growing dimensions `p_n = n + 2` satisfy `log p_n / n → 0`. -/
theorem tendsto_log_add_two_div :
    Tendsto (fun n : ℕ => Real.log ((n + 2 : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  refine h.congr fun n => ?_
  have hn : (1 : ℝ) * ((n + 2 : ℕ) : ℝ) + -2 = n := by
    push_cast
    ring
  simp only [Function.comp_apply, pow_one, hn]

/-- **The rate in growing dimension.** For `p_n = n + 2`, `ε₀ = α = C = 1` and the identity
covariance, for every `η > 0` there are `K` and `N` such that for all `n ≥ N` each of
`‖B_{k_n}(Σ̂) - 1‖` and `‖B_{k_n}(Σ̂)⁻¹ - 1⁻¹‖` exceeds `K (n⁻¹ log p_n)^{1/4}` with probability
at most `η`, where `k_n = ⌈(n⁻¹ log p_n)^{-1/4}⌉`. -/
example (η : ℝ) (hη : 0 < η) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      (Measure.pi fun _ : Fin n =>
          multivariateGaussian 0 (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ))
          {X | K * (Real.log ((n + 2 : ℕ) : ℝ) / n) ^ ((1 : ℝ) / (2 * (1 + 1))) <
            ‖band ⌈(Real.log ((n + 2 : ℕ) : ℝ) / n) ^ (-1 / (2 * ((1 : ℝ) + 1)))⌉₊
                ((n : ℝ)⁻¹ • ((center (Matrix.of fun i j => X i j))ᵀ *
                  center (Matrix.of fun i j => X i j))) - 1‖} ≤ ENNReal.ofReal η ∧
      (Measure.pi fun _ : Fin n =>
          multivariateGaussian 0 (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ))
          {X | K * (Real.log ((n + 2 : ℕ) : ℝ) / n) ^ ((1 : ℝ) / (2 * (1 + 1))) <
            ‖(band ⌈(Real.log ((n + 2 : ℕ) : ℝ) / n) ^ (-1 / (2 * ((1 : ℝ) + 1)))⌉₊
                ((n : ℝ)⁻¹ • ((center (Matrix.of fun i j => X i j))ᵀ *
                  center (Matrix.of fun i j => X i j))))⁻¹ - 1⁻¹‖} ≤
        ENNReal.ofReal η := by
  obtain ⟨K, N, h⟩ := banded_sampleCovariance_rate (fun n => n + 2)
    (fun n => Nat.le_add_left 2 n) tendsto_log_add_two_div one_pos one_pos one_pos η hη
  exact ⟨K, N, fun n hn => h n hn 1 (one_mem_bandableClass _ 1 zero_le_one)⟩

end MathlibExtTest.Probability.Statistics.CovarianceBandingRate
