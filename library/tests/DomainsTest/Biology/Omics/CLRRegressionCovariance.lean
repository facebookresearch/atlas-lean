/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.CLRRegressionCovariance
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Synthetic two- and three-taxon checks for CLR coefficient covariance

Two samples with exposures `-1` and `1` and an intercept have normalized Gram matrix `1`.
The raw errors are scaled coordinates of an identity-covariance Gaussian indexed by both
sample and taxon. The abundance model is realized by exponentiating the fitted log model,
with zero observation error. No biological observations or fitted data are used.
-/

@[expose] public section

set_option autoImplicit false

namespace DomainsTest.Biology.Omics.CLRRegressionCovariance

open Finset Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Omics.Normalization MathlibExt.Probability.Statistics.LinearModel
open Domains.Biology.Omics.CLRRegressionBias Domains.Biology.Omics.CLRRegressionCovariance
open scoped BigOperators

private def Z : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 1, 1]

private abbrev Outcome (q : ℕ) := EuclideanSpace ℝ (Fin 2 × Fin q)

private noncomputable abbrev P (q : ℕ) : Measure (Outcome q) := multivariateGaussian 0 1

private def θ {q : ℕ} (j : Fin q) (k : Fin 2) : ℝ := (j.val : ℝ) + k.val

private def raw {q : ℕ} (scale : Fin q → ℝ) (ω : Outcome q) (s : Fin 2) (j : Fin q) : ℝ :=
  scale j * ω (s, j)

private noncomputable def abundance {q : ℕ} (scale : Fin q → ℝ) (ω : Outcome q) (s : Fin 2) :
    PosComposition (Fin q) :=
  ⟨fun j ↦ Real.exp (Z s ⬝ᵥ θ j + raw scale ω s j), fun _ ↦ Real.exp_pos _⟩

private noncomputable def estimate {q : ℕ} (scale : Fin q → ℝ) (j : Fin q) (ω : Outcome q) : ℝ :=
  olsEstimator Z (fun s ↦ clr (abundance scale ω s) j) 0

private theorem coordL2 {q : ℕ} (ix : Fin 2 × Fin q) :
    MemLp (fun ω : Outcome q ↦ ω ix) 2 (P q) := by
  simpa using IsGaussian.memLp_dual (P q) (EuclideanSpace.proj ix) 2 (by simp)

private theorem rawCovariance {q : ℕ} (scale : Fin q → ℝ) (s t : Fin 2) (i j : Fin q) :
    cov[fun ω ↦ raw scale ω s i, fun ω ↦ raw scale ω t j; P q] =
      if s = t ∧ i = j then scale i ^ 2 else 0 := by
  simp only [raw, covariance_const_mul_left, covariance_const_mul_right]
  rw [covariance_eval_multivariateGaussian Matrix.PosSemidef.one]
  by_cases hst : s = t <;> by_cases hij : i = j <;>
    simp [Matrix.one_apply, hst, hij, pow_two]

private theorem gramUnit : IsUnit (Zᵀ * Z) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  norm_num [Z, Matrix.mul_apply, Fin.sum_univ_two]

private theorem normalizedGram : (2 : ℝ)⁻¹ • (Zᵀ * Z) = 1 := by
  ext s t
  fin_cases s <;> fin_cases t <;>
    norm_num [Z, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem syntheticCoefficients {q : ℕ} (scale : Fin q → ℝ) (i j : Fin q) :
    (i ≠ j → cov[estimate scale i, estimate scale j; P q] =
      (1 / 2 : ℝ) / q * (-(scale i ^ 2 + scale j ^ 2) + (∑ a, scale a ^ 2) / q)) ∧
    Var[estimate scale i; P q] =
      (1 / 2 : ℝ) / q * (((q : ℝ) - 2) * scale i ^ 2 + (∑ a, scale a ^ 2) / q) := by
  have hf : ∀ᵐ ω ∂P q, ∀ s, FitsAbundances (abundance scale ω s) (abundance scale ω s)
      (Z s) θ (raw scale ω s) (fun _ ↦ 0) :=
    Filter.Eventually.of_forall fun _ _ ↦ ⟨fun _ ↦ Real.log_exp _, fun _ ↦ (add_zero _).symm⟩
  have hc := clrCoefficient_covariance_and_variance gramUnit hf (fun a ↦ scale a ^ 2)
    (fun s a ↦ by simpa only [raw, add_zero] using (coordL2 (s, a)).const_mul (scale a))
    (fun s t a b ↦ by simpa only [add_zero] using rawCovariance scale s t a b) i j 0
  unfold estimate
  simpa only [Fintype.card_fin, Nat.cast_ofNat, normalizedGram, inv_one,
    Matrix.one_apply_eq] using hc

example : cov[estimate (![1, 2] : Fin 2 → ℝ) 0, estimate ![1, 2] 1; P 2] = -5 / 8 := by
  have h := (syntheticCoefficients (![1, 2] : Fin 2 → ℝ) 0 1).1 (by decide)
  norm_num [Fin.sum_univ_two] at h ⊢
  exact h

example : Var[estimate (![1, 2] : Fin 2 → ℝ) 0; P 2] = 5 / 8 := by
  have h := (syntheticCoefficients (![1, 2] : Fin 2 → ℝ) 0 1).2
  norm_num [Fin.sum_univ_two] at h ⊢
  exact h

-- A sufficiently large third raw variance makes the first pair's centered covariance positive.
example : cov[estimate (![1, 2, 5] : Fin 3 → ℝ) 0, estimate ![1, 2, 5] 1; P 3] = 5 / 6 := by
  have h := (syntheticCoefficients (![1, 2, 5] : Fin 3 → ℝ) 0 1).1 (by decide)
  norm_num [Fin.sum_univ_succ] at h ⊢
  exact h

example : cov[estimate (![1, 2, 5] : Fin 3 → ℝ) 0, estimate ![1, 2, 5] 2; P 3] = -8 / 3 := by
  have h := (syntheticCoefficients (![1, 2, 5] : Fin 3 → ℝ) 0 2).1 (by decide)
  norm_num [Fin.sum_univ_succ] at h ⊢
  exact h

example : Var[estimate (![1, 2, 5] : Fin 3 → ℝ) 0; P 3] = 11 / 6 := by
  have h := (syntheticCoefficients (![1, 2, 5] : Fin 3 → ℝ) 0 1).2
  norm_num [Fin.sum_univ_succ] at h ⊢
  exact h

end DomainsTest.Biology.Omics.CLRRegressionCovariance
