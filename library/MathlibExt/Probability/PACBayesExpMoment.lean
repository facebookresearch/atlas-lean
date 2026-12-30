/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.DonskerVaradhan
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# PAC-Bayes bounds from an exponential moment

Let `P` be a measure on samples `S`, let `π` be a prior probability measure on a parameter space
`Θ`, and let `f S θ` be a real function whose exponential has double integral
`∫⁻ S, ∫⁻ θ, exp (f S θ) ∂π ∂P ≤ B`. Then outside an event of outer `P`-measure at most `δ`,
every probability measure `ρ` on `Θ` with `KL(ρ ‖ π) < ∞` under which `f S` is integrable
satisfies `∫ f S dρ ≤ KL(ρ ‖ π) + log (B / δ)` (`pacBayes_of_lintegral_exp_le`).

This is the step that PAC-Bayes bounds share: a bound on the exponential moment of the
generalisation gap `f S θ = λ (R θ - r_S θ)` becomes a bound for all posteriors `ρ` at once.
`catoni_pacBayes` (bounded losses) and `pacBayes_of_hasSubgaussianMGF` (sub-Gaussian losses)
apply it.

## Implementation notes

Markov's inequality bounds the outer measure of the event where `∫⁻ θ, exp (f S θ) ∂π` reaches
`B / δ`. Off this event the integral is finite, and the Donsker–Varadhan inequality for integrable
functions, `integral_sub_log_integral_exp_le_integral_llr`, gives the bound for every `ρ`. The
measurability hypothesis is on `(S, θ) ↦ exp (f S θ)`, the function that is integrated.
-/

@[expose] public section

open MeasureTheory Set InformationTheory
open scoped ENNReal

namespace MathlibExt.Probability.PACBayes

open MathlibExt.InformationTheory.DonskerVaradhan

variable {𝒮 Θ : Type*} [MeasurableSpace 𝒮] [MeasurableSpace Θ]

/-- **PAC-Bayes bound from an exponential moment.** Let $P$ be a measure on a measurable space
$\mathcal S$ of samples, let $\pi$ be a probability measure on a measurable space $\Theta$ of
parameters, and let $f : \mathcal S \times \Theta \to \mathbb{R}$ be such that
$(S, \theta) \mapsto e^{f(S, \theta)}$ is measurable and
$\int \int e^{f(S, \theta)} \, d\pi(\theta) \, dP(S) \le B$ for a real $B > 0$. Let $\delta > 0$.
Then the set of samples $S$ for which some probability measure $\rho$ on $\Theta$ with
$\mathrm{KL}(\rho \,\|\, \pi) < \infty$, under which $f(S, \cdot)$ is integrable, violates
$$\int f(S, \theta) \, d\rho(\theta) \le \mathrm{KL}(\rho \,\|\, \pi) + \log(B / \delta)$$
has outer measure at most $\delta$ under $P$.

Source: derived here. -/
theorem pacBayes_of_lintegral_exp_le (P : Measure 𝒮) (π : Measure Θ) [IsProbabilityMeasure π]
    {f : 𝒮 → Θ → ℝ} (hf : Measurable fun p : 𝒮 × Θ => ENNReal.ofReal (Real.exp (f p.1 p.2)))
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hexp : ∫⁻ S, ∫⁻ θ, ENNReal.ofReal (Real.exp (f S θ)) ∂π ∂P ≤ ENNReal.ofReal B) :
    P {S | ¬ ∀ ρ : Measure Θ, IsProbabilityMeasure ρ → klDiv ρ π ≠ ⊤ → Integrable (f S) ρ →
        ∫ θ, f S θ ∂ρ ≤ (klDiv ρ π).toReal + Real.log (B / δ)} ≤ ENNReal.ofReal δ := by
  set G : 𝒮 → ℝ≥0∞ := fun S => ∫⁻ θ, ENNReal.ofReal (Real.exp (f S θ)) ∂π with hG_def
  have hG : Measurable G := hf.lintegral_prod_right'
  set ε := ENNReal.ofReal (B / δ) with hε_def
  have hε0 : ε ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos hB hδ)).ne'
  have hεtop : ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {S | ¬ ∀ ρ : Measure Θ, IsProbabilityMeasure ρ → klDiv ρ π ≠ ⊤ →
      Integrable (f S) ρ → ∫ θ, f S θ ∂ρ ≤ (klDiv ρ π).toReal + Real.log (B / δ)} ⊆
      {S | ε ≤ G S} := by
    intro S hS
    simp only [mem_ofPred_eq, not_forall, not_le] at hS
    obtain ⟨ρ, hρ, hKL, hfρ, hlt⟩ := hS
    change ε ≤ ∫⁻ θ, ENNReal.ofReal (Real.exp (f S θ)) ∂π
    by_cases htop : ∫⁻ θ, ENNReal.ofReal (Real.exp (f S θ)) ∂π = ⊤
    · rw [htop]
      exact le_top
    have hmeas : Measurable fun θ => Real.exp (f S θ) := by
      have h : (fun θ => Real.exp (f S θ)) =
          fun θ => (ENNReal.ofReal (Real.exp (f S θ))).toReal :=
        funext fun θ => (ENNReal.toReal_ofReal (Real.exp_pos _).le).symm
      rw [h]
      exact ENNReal.measurable_toReal.comp (hf.comp (measurable_const.prodMk measurable_id))
    have hexpπ : Integrable (fun θ => Real.exp (f S θ)) π :=
      (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
        (ae_of_all _ fun θ => (Real.exp_pos _).le)).1 htop
    obtain ⟨hμν, h_int⟩ := klDiv_ne_top_iff.mp hKL
    have hDV := integral_sub_log_integral_exp_le_integral_llr hμν h_int hfρ hexpπ
    rw [← toReal_klDiv_of_measure_eq hμν (by simp)] at hDV
    have hpos := integral_exp_pos (μ := π) hexpπ
    have hlog : Real.log (B / δ) < Real.log (∫ θ, Real.exp (f S θ) ∂π) := by linarith
    have hlt' : B / δ < ∫ θ, Real.exp (f S θ) ∂π :=
      (Real.log_lt_log_iff (div_pos hB hδ) hpos).1 hlog
    rw [← ofReal_integral_eq_lintegral_ofReal hexpπ (ae_of_all _ fun θ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hlt'.le
  calc P _ ≤ P {S | ε ≤ G S} := measure_mono hsub
    _ ≤ (∫⁻ S, G S ∂P) / ε := meas_ge_le_lintegral_div hG.aemeasurable hε0 hεtop
    _ ≤ ENNReal.ofReal B / ε := by gcongr
    _ = ENNReal.ofReal δ := by
        rw [hε_def, ← ENNReal.ofReal_div_of_pos (div_pos hB hδ)]
        congr 1
        field_simp

end MathlibExt.Probability.PACBayes
