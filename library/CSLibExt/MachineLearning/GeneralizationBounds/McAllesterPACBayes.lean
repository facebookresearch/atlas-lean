/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import MathlibExt.Probability.PACBayesExpMoment
import MathlibExt.Probability.PACBayes
import MathlibExt.Probability.Concentration.SubgaussianSquareMoment
import Mathlib.MeasureTheory.Integral.Pi

/-!
# McAllester's PAC-Bayes bound

For a jointly measurable loss $\ell(\theta, z) \in [0, 1]$, a prior probability measure $P$ on
$\Theta$, a sample $S$ of $m \ge 2$ independent draws from a law $D$ and $\delta > 0$, write
$L_D(\theta)$ for the risk and $L_S(\theta)$ for the empirical risk. Outside an event of outer
probability at most $\delta$, every posterior probability measure $Q$ with
$\mathrm{KL}(Q \,\|\, P) < \infty$ satisfies (`mcallester_pacBayes_sqrt`)

$$
\mathbb{E}_{Q} L_D \le \mathbb{E}_{Q} L_S +
  \sqrt{\frac{\mathrm{KL}(Q \,\|\, P) + \log(\sqrt{m}/\delta)}{2(m - 1)}},
$$

and so also the bound with $\log(m/\delta)$ in place of $\log(\sqrt{m}/\delta)$
(`mcallester_pacBayes`), since $\sqrt{m} \le m$.

For one hypothesis $\theta$, with $\Delta = L_D(\theta) - L_S(\theta)$, the exponential moment
$\mathbb{E}_S\, e^{2(m - 1)\Delta^2}$ is at most $\sqrt{m}$
(`ProbabilityTheory.subgaussian_empirical_mean_deviation`). Tonelli's theorem and the change of
measure of `pacBayes_of_lintegral_exp_le` bound $2(m - 1)\,\mathbb{E}_Q \Delta^2$ by
$\mathrm{KL}(Q \,\|\, P) + \log(\sqrt{m}/\delta)$ for all $Q$ at once, and Jensen's inequality
gives $(\mathbb{E}_Q \Delta)^2 \le \mathbb{E}_Q \Delta^2$.

## References

* D. A. McAllester, *PAC-Bayesian stochastic model selection*, Machine Learning 51 (2003).
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014), Theorem 31.1.
-/

public section

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open CSLibExt.MachineLearning.GeneralizationBounds
open scoped ENNReal

namespace MathlibExt.Probability.PACBayes

variable {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]

omit [MeasurableSpace Θ] in
-- The exponential moment of the scaled squared gap of one hypothesis, read on the coordinates of
-- the product law.
private theorem lintegral_exp_mul_sq_le_sqrt (D : Measure Z) [IsProbabilityMeasure D]
    {ℓ : Θ → Z → ℝ} {θ : Θ} (hmeas : Measurable (ℓ θ)) (hℓ01 : ∀ θ z, ℓ θ z ∈ Icc 0 1)
    (m : ℕ) [NeZero m] :
    ∫⁻ S, ENNReal.ofReal (exp (2 * (m - 1) * (risk ℓ D θ - empiricalRisk ℓ S θ) ^ 2))
        ∂(Measure.pi fun _ : Fin m ↦ D) ≤ ENNReal.ofReal √m := by
  set P := Measure.pi fun _ : Fin m ↦ D with hP
  have hLaw : ∀ j : Fin m, HasLaw (fun S : Fin m → Z ↦ S j) D P := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  obtain ⟨-, hint, hle⟩ := subgaussian_empirical_mean_deviation (NeZero.pos m)
    (fun (j : Fin m) (S : Fin m → Z) ↦ S j) (iIndepFun_pi fun _ ↦ aemeasurable_id) hLaw hmeas
    (hℓ01 θ)
  have hgap : ∀ S : Fin m → Z, risk ℓ D θ - empiricalRisk ℓ S θ =
      (∫ z, ℓ θ z ∂D) - (∑ j, ℓ θ (S j)) / (m : ℝ) := fun S ↦ by
    rw [risk, empiricalRisk, one_div, inv_mul_eq_div]
  simp only [hgap]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun S ↦ (exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal hle

-- Joint measurability of the exponential of a multiple of the squared gap.
private theorem measurable_exp_gap (D : Measure Z) [IsProbabilityMeasure D] {ℓ : Θ → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (m : ℕ) [NeZero m] (c : ℝ) :
    Measurable fun p : (Fin m → Z) × Θ ↦
      ENNReal.ofReal (exp (c * (risk ℓ D p.2 - empiricalRisk ℓ p.1 p.2) ^ 2)) := by
  have hR : Measurable fun θ ↦ risk ℓ D θ :=
    (hℓ.stronglyMeasurable.integral_prod_right' (ν := D)).measurable
  have hsum : Measurable fun p : (Fin m → Z) × Θ ↦ ∑ j, ℓ p.2 (p.1 j) :=
    Finset.measurable_sum _ fun j _ ↦
      hℓ.comp (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst))
  have hr : Measurable fun p : (Fin m → Z) × Θ ↦ empiricalRisk ℓ p.1 p.2 := by
    simp only [empiricalRisk]
    exact measurable_const.mul hsum
  exact ENNReal.measurable_ofReal.comp ((measurable_const.mul
    (((hR.comp measurable_snd).sub hr).pow_const 2)).exp)

/-- **McAllester's PAC-Bayes bound with $\log(\sqrt{m}/\delta)$: for a prior probability measure
$P$ on $\Theta$, a probability law $D$ on $Z$, a jointly measurable loss $\ell$ with values in
$[0, 1]$, a sample size $m \ge 2$ and $\delta > 0$, outside an event of outer probability at most
$\delta$ under $m$ independent draws $S$ from $D$, every posterior probability measure $Q$ on
$\Theta$ with $\mathrm{KL}(Q \,\|\, P) < \infty$ satisfies
$\mathbb E_Q L_D \le \mathbb E_Q L_S + \sqrt{(\mathrm{KL}(Q\|P)+\log(\sqrt m/\delta))/(2(m-1))}$.**
Here $L_D(\theta) = \int \ell(\theta, z)\, dD(z)$ is the risk and
$L_S(\theta) = \frac1m \sum_j \ell(\theta, S_j)$ the empirical risk. The posterior may depend on
the sample; the outer measure needs no measurability of the event. When
$\mathrm{KL}(Q \,\|\, P) = \infty$ the bound is vacuous and is not stated.

Source: in substance, D. A. McAllester, *PAC-Bayesian stochastic model selection*, Machine
Learning 51 (2003); S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014), Theorem 31.1. -/
theorem mcallester_pacBayes_sqrt (P : Measure Θ) [IsProbabilityMeasure P] (D : Measure Z)
    [IsProbabilityMeasure D] (ℓ : Θ → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ θ z, ℓ θ z ∈ Icc 0 1) (m : ℕ) [NeZero m] (hm : 2 ≤ m) {δ : ℝ} (hδ₀ : 0 < δ) :
    (Measure.pi fun _ : Fin m ↦ D) {S | ¬ ∀ Q : Measure Θ, IsProbabilityMeasure Q →
      klDiv Q P ≠ ⊤ → ∫ θ, risk ℓ D θ ∂Q ≤ ∫ θ, empiricalRisk ℓ S θ ∂Q +
        √(((klDiv Q P).toReal + Real.log (√m / δ)) / (2 * (m - 1)))} ≤ ENNReal.ofReal δ := by
  set Pm := Measure.pi fun _ : Fin m ↦ D with hPm
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set c : ℝ := 2 * (m - 1) with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set f : (Fin m → Z) → Θ → ℝ :=
    fun S θ ↦ c * (risk ℓ D θ - empiricalRisk ℓ S θ) ^ 2 with hfdef
  have hf : Measurable fun p : (Fin m → Z) × Θ ↦ ENNReal.ofReal (exp (f p.1 p.2)) :=
    measurable_exp_gap D hℓ m c
  have hsec : ∀ θ, Measurable (ℓ θ) := fun θ ↦ hℓ.comp (measurable_const.prodMk measurable_id)
  have hexp : ∫⁻ S, ∫⁻ θ, ENNReal.ofReal (exp (f S θ)) ∂P ∂Pm ≤ ENNReal.ofReal √m := by
    rw [lintegral_lintegral_swap hf.aemeasurable]
    calc ∫⁻ θ, ∫⁻ S, ENNReal.ofReal (exp (f S θ)) ∂Pm ∂P ≤ ∫⁻ _θ, ENNReal.ofReal √m ∂P :=
          lintegral_mono fun θ ↦ lintegral_exp_mul_sq_le_sqrt D (hsec θ) hℓ01 m
      _ = ENNReal.ofReal √m := by simp
  have hbad := pacBayes_of_lintegral_exp_le Pm P hf (B := √m) (by positivity) hδ₀ hexp
  refine le_trans (measure_mono fun S hS ↦ ?_) hbad
  simp only [mem_ofPred_eq] at hS ⊢
  intro hgood
  apply hS
  intro Q hQ hKL
  have hR : Measurable fun θ ↦ risk ℓ D θ :=
    (hℓ.stronglyMeasurable.integral_prod_right' (ν := D)).measurable
  have hr : Measurable fun θ ↦ empiricalRisk ℓ S θ := by
    simp only [empiricalRisk]
    exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      hℓ.comp (measurable_id.prodMk measurable_const))
  have hRb : ∀ θ, risk ℓ D θ ∈ Icc 0 1 := risk_mem_Icc D hℓ hℓ01
  have hrb : ∀ θ, empiricalRisk ℓ S θ ∈ Icc 0 1 := fun θ ↦ by
    simpa only [empiricalRisk, one_div] using empiricalRisk_mem_Icc hℓ01 (NeZero.pos m) θ S
  set Y : Θ → ℝ := fun θ ↦ risk ℓ D θ - empiricalRisk ℓ S θ with hY
  have hYm : Measurable Y := hR.sub hr
  have hY1 : ∀ θ, Y θ ∈ Icc (-1) 1 := fun θ ↦
    ⟨by linarith [(hRb θ).1, (hrb θ).2], by linarith [(hRb θ).2, (hrb θ).1]⟩
  have hintY : Integrable Y Q := Integrable.of_mem_Icc (-1) 1 hYm.aemeasurable (ae_of_all _ hY1)
  have hintY2 : Integrable (fun θ ↦ Y θ ^ 2) Q :=
    Integrable.of_mem_Icc 0 1 (hYm.pow_const 2).aemeasurable (ae_of_all _ fun θ ↦
      ⟨sq_nonneg _, by nlinarith [(hY1 θ).1, (hY1 θ).2]⟩)
  have hintR : Integrable (fun θ ↦ risk ℓ D θ) Q :=
    Integrable.of_mem_Icc 0 1 hR.aemeasurable (ae_of_all _ hRb)
  have hintr : Integrable (fun θ ↦ empiricalRisk ℓ S θ) Q :=
    Integrable.of_mem_Icc 0 1 hr.aemeasurable (ae_of_all _ hrb)
  have hbound := hgood Q hQ hKL (hintY2.const_mul c)
  have hfY : ∫ θ, f S θ ∂Q = c * ∫ θ, Y θ ^ 2 ∂Q := integral_const_mul c _
  rw [hfY] at hbound
  -- Jensen's inequality for the square.
  have hjensen : (∫ θ, Y θ ∂Q) ^ 2 ≤ ∫ θ, Y θ ^ 2 ∂Q :=
    (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le (continuous_pow 2).continuousOn
      isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hintY hintY2
  have hYint : ∫ θ, Y θ ∂Q = ∫ θ, risk ℓ D θ ∂Q - ∫ θ, empiricalRisk ℓ S θ ∂Q :=
    integral_sub hintR hintr
  have hsq2 : (∫ θ, Y θ ∂Q) ^ 2 ≤
      ((klDiv Q P).toReal + Real.log (√m / δ)) / (2 * (m - 1)) := by
    rw [← hc, le_div_iff₀ hc0]
    nlinarith
  have := abs_le_sqrt hsq2
  rw [hYint] at this
  linarith [le_abs_self (∫ θ, risk ℓ D θ ∂Q - ∫ θ, empiricalRisk ℓ S θ ∂Q)]

/-- **McAllester's PAC-Bayes bound: for a prior probability measure $P$ on $\Theta$, a
probability law $D$ on $Z$, a jointly measurable loss $\ell$ with values in $[0, 1]$, a sample
size $m \ge 2$ and $\delta > 0$, outside an event of outer probability at most $\delta$ under $m$
independent draws $S$ from $D$, every posterior probability measure $Q$ on $\Theta$ with
$\mathrm{KL}(Q \,\|\, P) < \infty$ satisfies
$\mathbb E_Q L_D \le \mathbb E_Q L_S + \sqrt{(\mathrm{KL}(Q\|P) + \log(m/\delta))/(2(m-1))}$.**
Here $L_D(\theta) = \int \ell(\theta, z)\, dD(z)$ is the risk and
$L_S(\theta) = \frac1m \sum_j \ell(\theta, S_j)$ the empirical risk. The posterior may depend on
the sample; the outer measure needs no measurability of the event. When
$\mathrm{KL}(Q \,\|\, P) = \infty$ the bound is vacuous and is not stated.

Source: in substance, D. A. McAllester, *PAC-Bayesian stochastic model selection*, Machine
Learning 51 (2003); S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014), Theorem 31.1. -/
theorem mcallester_pacBayes (P : Measure Θ) [IsProbabilityMeasure P] (D : Measure Z)
    [IsProbabilityMeasure D] (ℓ : Θ → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ θ z, ℓ θ z ∈ Icc 0 1) (m : ℕ) [NeZero m] (hm : 2 ≤ m) {δ : ℝ} (hδ₀ : 0 < δ) :
    (Measure.pi fun _ : Fin m ↦ D) {S | ¬ ∀ Q : Measure Θ, IsProbabilityMeasure Q →
      klDiv Q P ≠ ⊤ → ∫ θ, risk ℓ D θ ∂Q ≤ ∫ θ, empiricalRisk ℓ S θ ∂Q +
        √(((klDiv Q P).toReal + Real.log (m / δ)) / (2 * (m - 1)))} ≤ ENNReal.ofReal δ := by
  refine le_trans (measure_mono fun S hS ↦ ?_) (mcallester_pacBayes_sqrt P D ℓ hℓ hℓ01 m hm hδ₀)
  simp only [mem_ofPred_eq] at hS ⊢
  intro hgood
  apply hS
  intro Q hQ hKL
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hlog : Real.log (√m / δ) ≤ Real.log (m / δ) := by
    refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hδ₀.le)
    calc √(m : ℝ) ≤ √(m : ℝ) * √(m : ℝ) := le_mul_of_one_le_right (sqrt_nonneg _)
          (one_le_sqrt.2 hm1)
      _ = m := mul_self_sqrt (by positivity)
  have hm2 : (0 : ℝ) ≤ 2 * (m - 1) := by linarith
  have hmono := sqrt_le_sqrt (div_le_div_of_nonneg_right
    (by linarith : (klDiv Q P).toReal + Real.log (√m / δ) ≤ (klDiv Q P).toReal +
      Real.log (m / δ)) hm2)
  have hg := hgood Q hQ hKL
  linarith

end MathlibExt.Probability.PACBayes
