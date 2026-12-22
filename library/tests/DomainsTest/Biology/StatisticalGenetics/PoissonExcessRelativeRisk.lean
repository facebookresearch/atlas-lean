/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.PoissonExcessRelativeRisk

/-!
# Corollaries of the SUMA-corrected variance theorem

These tests cover zero-count likelihoods, symmetry of information, the covariance
formulas for unit dose covariance, agreement of local fits, and sensitivity without
effect modification.
-/

namespace DomainsTest.Biology.StatisticalGenetics.PoissonExcessRelativeRisk

open MeasureTheory ProbabilityTheory Matrix Filter
open MathlibExt.Probability.Finance.PortfolioVariance (covMatrix)
open WantedExt.Biology.PoissonExcessRelativeRiskWanted
open scoped BigOperators Topology

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ) (z : Fin n → ℝ) (x : Ω → Fin n → ℝ)
  (sm sa : Ω → ℝ) (um ua : Fin n → Ω → ℝ)
  (ht : ∀ i, 0 < d.time i) (hz : ∀ i, 0 < hazard d θ z i)
  (hx : Measurable x) (hx₂ : ∀ i, MemLp (fun ω => x ω i) 2 P)
  (hmean : ∀ ω i, 0 ≤ countMean d θ (x ω) i) (hsuma : IsSUMA P x z sm sa um ua)
  (hI : (information d θ z).det ≠ 0)
  (hkernel : Measurable (fun ω => countLaw d θ (x ω)))

include ht hz hx hx₂ hmean hsuma hI hkernel in
private lemma zero_counts :
    (countLaw d θ z).real {(0 : Fin n → ℕ)} =
      Real.exp (-∑ i, countMean d θ z i) ∧
    survivalLikelihood d θ z 0 = Real.exp (-∑ i, countMean d θ z i) := by
  obtain ⟨hl, _, _, _, _, _, _⟩ :=
    poisson_err_suma_corrected_variance P n d θ z x sm sa um ua ht hz hx hx₂ hmean hsuma hI hkernel
  obtain ⟨hmass, hsurvival⟩ := hl z (fun i => mul_nonneg (ht i).le (hz i).le) 0
  have hlik : likelihood d θ z 0 = Real.exp (-∑ i, countMean d θ z i) := by
    simp only [likelihood, poissonLik, Pi.zero_apply, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one]
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  exact ⟨hmass.trans hlik, by simpa using hsurvival.trans (by simp [hlik])⟩

include ht hz hx hx₂ hmean hsuma hI hkernel in
private lemma information_symmetric :
    (information d θ z)ᵀ = information d θ z := by
  obtain ⟨_, hi, _, _, _, _, _⟩ :=
    poisson_err_suma_corrected_variance P n d θ z x sm sa um ua ht hz hx hx₂ hmean hsuma hI hkernel
  rw [hi, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

include ht hz hx hx₂ hmean hsuma hI hkernel in
private lemma unit_dose_covariance (hV : covMatrix P (fun i ω => x ω i) = 1) :
    let N := mixtureLaw P d θ x
    let I := information d θ z
    let M := logRateDerivatives d θ z * doseSensitivity d θ
    covMatrix N (fun j y => score d θ z (fun i => (y i : ℝ)) j) =
      I + θ 4 ^ 2 • (M * Mᵀ) ∧
    covMatrix N (fun j y => linearizedEstimate d θ z (fun i => (y i : ℝ)) j) =
      I⁻¹ + θ 4 ^ 2 • (I⁻¹ * M * Mᵀ * I⁻¹) := by
  obtain ⟨_, _, hs, hc, _, _, _⟩ :=
    poisson_err_suma_corrected_variance P n d θ z x sm sa um ua ht hz hx hx₂ hmean hsuma hI hkernel
  simpa only [hV, Matrix.mul_one] using And.intro hs hc

include ht hz hx hx₂ hmean hsuma hI hkernel in
private lemma fits_agree_to_first_order
    (f g : (Fin n → ℝ) → (Fin 8 → ℝ))
    (hf : f (countMean d θ z) = θ) (hg : g (countMean d θ z) = θ)
    (hdf : DifferentiableAt ℝ f (countMean d θ z))
    (hdg : DifferentiableAt ℝ g (countMean d θ z))
    (hsf : ∀ᶠ y in 𝓝 (countMean d θ z), score d (f y) z y = 0)
    (hsg : ∀ᶠ y in 𝓝 (countMean d θ z), score d (g y) z y = 0) :
    (fun y => f y - g y) =o[𝓝 (countMean d θ z)] (fun y => y - countMean d θ z) := by
  obtain ⟨_, _, _, _, he, _, _⟩ :=
    poisson_err_suma_corrected_variance P n d θ z x sm sa um ua ht hz hx hx₂ hmean hsuma hI hkernel
  refine ((he f hf hdf hsf).sub (he g hg hdg hsg)).congr_left fun y => ?_
  simp only [sub_sub_sub_cancel_right]

include ht hz hx hx₂ hmean hsuma hI hkernel in
private lemma unmodified_dose_derivative
    (hm : ∀ i, θ 5 * d.modifier 0 i + θ 6 * d.modifier 1 i = 0) (i : Fin n) :
    deriv (fun u => countMean d θ (Function.update z i u) i) (z i) =
      θ 4 * (d.time i * backgroundRate d θ i) := by
  obtain ⟨_, _, _, _, _, hd, hg⟩ :=
    poisson_err_suma_corrected_variance P n d θ z x sm sa um ua ht hz hx hx₂ hmean hsuma hI hkernel
  simpa only [hg hm, Matrix.diagonal_apply_eq] using hd i

end DomainsTest.Biology.StatisticalGenetics.PoissonExcessRelativeRisk
