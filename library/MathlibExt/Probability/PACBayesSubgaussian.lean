/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PACBayes

/-!
# A PAC-Bayes bound for sub-Gaussian losses

Let the loss `ℓ θ z` be such that `ℓ θ - R θ` is sub-Gaussian under `D` with variance proxy `c`
for every `θ`, in the sense of Mathlib's `HasSubgaussianMGF`, where `R θ = ∫ ℓ θ z dD` is the
risk. Let `S` be an i.i.d. sample of size `n` from `D`, with empirical risk
`r_S θ = (1/n) ∑ᵢ ℓ θ Sᵢ`, and let `π` be a prior on `Θ`. For `λ > 0` and `δ > 0`, outside an
event of outer probability at most `δ`, every probability measure `ρ` on `Θ` with
`KL(ρ ‖ π) < ∞` under which `R` and `r_S` are integrable satisfies

`∫ R dρ ≤ ∫ r_S dρ + λ c / (2 n) + (KL(ρ ‖ π) + log (1/δ)) / λ`

(`pacBayes_of_hasSubgaussianMGF`). Losses with values in `[0, C]` satisfy the hypothesis with
`c = C² / 4` (Mathlib's `hasSubgaussianMGF_of_mem_Icc`), and the bound is then
`catoni_pacBayes`.

## Implementation notes

For each `θ`, the centred losses at the sample points are independent and sub-Gaussian, so
their sum is sub-Gaussian with variance proxy `n c` (Mathlib's
`HasSubgaussianMGF.sum_of_iIndepFun`), which bounds `E_S exp (λ (R θ - r_S θ))` by
`exp (λ² c / (2 n))`. Tonelli's theorem integrates this bound against `π`, and
`pacBayes_of_lintegral_exp_le` turns it into the bound for all posteriors.

## References

* P. Alquier, User-friendly introduction to PAC-Bayes bounds, *Foundations and Trends in Machine
  Learning* 17 (2024), arXiv:2110.11216, Theorem 2.1 (Catoni's bound) (not read; unverified),
  for losses with values in `[0, C]`.
-/

@[expose] public section

open MeasureTheory Set InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.PACBayes

variable {Θ 𝒵 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒵]

-- The exponential moment of the generalisation gap for one parameter, for a sub-Gaussian loss.
private theorem lintegral_pi_exp_le_of_hasSubgaussianMGF (D : Measure 𝒵) [IsProbabilityMeasure D]
    {g : 𝒵 → ℝ} (hg : Measurable g) {c : ℝ≥0}
    (hsub : HasSubgaussianMGF (fun z => g z - ∫ z', g z' ∂D) c D) {n : ℕ} (hn : 0 < n)
    (lam : ℝ) :
    ∫⁻ S, ENNReal.ofReal (Real.exp (lam * (∫ z, g z ∂D - (n : ℝ)⁻¹ * ∑ i, g (S i))))
        ∂(Measure.pi fun _ : Fin n => D) ≤ ENNReal.ofReal (Real.exp (lam ^ 2 * c / (2 * n))) := by
  set E := ∫ z, g z ∂D with hE
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hX : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (fun S : Fin n → 𝒵 => g (S i) - E) c (Measure.pi fun _ : Fin n => D) := by
    intro i _
    have h := hsub
    rw [← (measurePreserving_eval (fun _ : Fin n => D) i).map_eq] at h
    exact h.of_map (measurePreserving_eval (fun _ : Fin n => D) i).measurable.aemeasurable
  have hind : iIndepFun (fun (i : Fin n) (S : Fin n → 𝒵) => g (S i) - E)
      (Measure.pi fun _ : Fin n => D) :=
    iIndepFun_pi (X := fun _ z => g z - E) fun _ => (hg.sub measurable_const).aemeasurable
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind hX
  have key : ∀ S : Fin n → 𝒵, lam * (E - (n : ℝ)⁻¹ * ∑ i, g (S i)) =
      -(lam / n) * ∑ i, (g (S i) - E) := by
    intro S
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  simp_rw [key]
  rw [← ofReal_integral_eq_lintegral_ofReal (hsum.integrable_exp_mul _)
    (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ((hsum.mgf_le _).trans_eq ?_)
  congr 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

-- Tonelli: the exponential moment bound integrated against the prior.
private theorem lintegral_pi_lintegral_exp_le_of_hasSubgaussianMGF (π : Measure Θ)
    [IsProbabilityMeasure π] (D : Measure 𝒵) [IsProbabilityMeasure D] {ℓ : Θ → 𝒵 → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {c : ℝ≥0}
    (hsub : ∀ θ, HasSubgaussianMGF (fun z => ℓ θ z - ∫ z', ℓ θ z' ∂D) c D) {n : ℕ} (hn : 0 < n)
    (lam : ℝ) :
    ∫⁻ S, ∫⁻ θ, ENNReal.ofReal (Real.exp (lam *
        (∫ z, ℓ θ z ∂D - (n : ℝ)⁻¹ * ∑ i, ℓ θ (S i)))) ∂π ∂(Measure.pi fun _ : Fin n => D)
      ≤ ENNReal.ofReal (Real.exp (lam ^ 2 * c / (2 * n))) := by
  rw [lintegral_lintegral_swap (measurable_ofReal_exp_gap D hℓ n lam).aemeasurable]
  calc _ ≤ ∫⁻ _θ, ENNReal.ofReal (Real.exp (lam ^ 2 * c / (2 * n))) ∂π :=
        lintegral_mono fun θ => lintegral_pi_exp_le_of_hasSubgaussianMGF D
          (hℓ.comp (measurable_const.prodMk measurable_id)) (hsub θ) hn lam
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- **PAC-Bayes bound for sub-Gaussian losses.** Let $\Theta$ and $\mathcal Z$ be measurable
spaces, let a loss $\ell : \Theta \times \mathcal Z \to \mathbb{R}$ be jointly measurable, let
$n \ge 1$ and let $S = (S_1, \dots, S_n)$ be an i.i.d. sample from a probability measure $D$ on
$\mathcal Z$, and let $\pi$ be a prior probability measure on $\Theta$. Write
$R(\theta) = \int \ell(\theta, z) \, dD(z)$ for the risk and
$r_S(\theta) = \frac1n \sum_i \ell(\theta, S_i)$ for the empirical risk. Suppose that for every
$\theta$ the centred loss is sub-Gaussian with variance proxy $\sigma^2$: the function
$z \mapsto e^{t (\ell(\theta, z) - R(\theta))}$ is $D$-integrable, with integral at most
$e^{\sigma^2 t^2 / 2}$, for every real $t$. Let $\lambda > 0$ and $\delta > 0$. Then the set of
samples $S$ for which some probability measure $\rho$ on $\Theta$ with
$\mathrm{KL}(\rho \,\|\, \pi) < \infty$, under which $R$ and $r_S$ are integrable, violates
$$\int R \, d\rho \le \int r_S \, d\rho + \frac{\lambda \sigma^2}{2n} +
\frac{\mathrm{KL}(\rho \,\|\, \pi) + \log(1/\delta)}{\lambda}$$
has outer probability at most $\delta$.

Source: derived here, except for losses with values in $[0, C]$ (which satisfy the hypothesis
with $\sigma = C/2$), where it is P. Alquier, User-friendly introduction to PAC-Bayes bounds,
*Foundations and Trends in Machine Learning* 17 (2024), arXiv:2110.11216, Theorem 2.1 (Catoni's
bound) (not read; unverified). -/
theorem pacBayes_of_hasSubgaussianMGF (π : Measure Θ) [IsProbabilityMeasure π] (D : Measure 𝒵)
    [IsProbabilityMeasure D] {ℓ : Θ → 𝒵 → ℝ} (hℓ : Measurable (Function.uncurry ℓ)) {c : ℝ≥0}
    (hsub : ∀ θ, HasSubgaussianMGF (fun z => ℓ θ z - ∫ z', ℓ θ z' ∂D) c D) {n : ℕ} (hn : 0 < n)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n => D)
      {S | ¬ ∀ ρ : Measure Θ, IsProbabilityMeasure ρ → klDiv ρ π ≠ ⊤ →
        Integrable (fun θ => ∫ z, ℓ θ z ∂D) ρ →
        Integrable (fun θ => (n : ℝ)⁻¹ * ∑ i, ℓ θ (S i)) ρ →
        ∫ θ, (∫ z, ℓ θ z ∂D) ∂ρ ≤ ∫ θ, ((n : ℝ)⁻¹ * ∑ i, ℓ θ (S i)) ∂ρ
          + lam * c / (2 * n) + ((klDiv ρ π).toReal + Real.log (1 / δ)) / lam}
      ≤ ENNReal.ofReal δ := by
  set b := lam ^ 2 * (c : ℝ) / (2 * n) with hb_def
  refine (measure_mono ?_).trans (pacBayes_of_lintegral_exp_le (Measure.pi fun _ : Fin n => D) π
    (f := fun S θ => lam * (∫ z, ℓ θ z ∂D - (n : ℝ)⁻¹ * ∑ i, ℓ θ (S i)))
    (measurable_ofReal_exp_gap D hℓ n lam) (Real.exp_pos b) hδ
    (lintegral_pi_lintegral_exp_le_of_hasSubgaussianMGF π D hℓ hsub hn lam))
  intro S hS
  simp only [mem_ofPred_eq, not_forall, not_le] at hS ⊢
  obtain ⟨ρ, hρ, hKL, hRint, hrint, hlt⟩ := hS
  refine ⟨ρ, hρ, hKL, (hRint.sub hrint).const_mul lam, ?_⟩
  rw [integral_const_mul, integral_sub hRint hrint, mul_sub,
    Real.log_div (Real.exp_pos b).ne' hδ.ne', Real.log_exp]
  have h1 := mul_lt_mul_of_pos_left hlt hlam
  rw [mul_add, mul_add, mul_div_cancel₀ _ hlam.ne', one_div, Real.log_inv] at h1
  have h2 : lam * (lam * (c : ℝ) / (2 * n)) = b := by rw [hb_def]; ring
  linarith

end MathlibExt.Probability.PACBayes
