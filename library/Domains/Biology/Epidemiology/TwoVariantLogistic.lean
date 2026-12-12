/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Logistic
public import Domains.Biology.Epidemiology.EulerLotka
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Independence.Basic

/-!
# Two-variant logistic replacement and the selection coefficient

The derived-variant frequency under wild-type growth `r` and derived growth `r * (1 + s)`,
for positive initial abundances `N_D`, `N_G`, is the logistic curve with rate `r * s`,
capacity one and initial frequency `N_G / (N_G + N_D)`. Its log-odds are affine in time.
Measurable, independent genotype samples whose derived-variant probability equals the
prevalence at their sampling time have the Bernoulli logistic-regression log-likelihood.
Frequency data identify only the product `r * s`, and an exponential and a fixed
generation interval with the same mean `τ > 0` give different Euler–Lotka reproduction
numbers `1 + r * τ` and `exp (r * τ)` when `r ≠ 0` and `-1 < r * τ`, so the mean alone
does not determine the conversion.

## Main results

* `WantedExt.Biology.TwoVariantLogisticWanted.derivedFrequency`: derived-variant prevalence.
* `WantedExt.Biology.TwoVariantLogisticWanted.regressionLogLikelihood`: Bernoulli
  logistic-regression log-likelihood.
* `WantedExt.Biology.TwoVariantLogisticWanted.two_variant_logistic_replacement`: the
  logistic replacement statement with the selection coefficient.

## References

* E. Volz, V. Hill, J. T. McCrone et al., "Evaluating the effects of SARS-CoV-2 spike
  mutation D614G on transmissibility and pathogenicity", Cell 184 (2021), 64–75, Methods
  ("Logistic growth model") and Table 1, https://doi.org/10.1016/j.cell.2020.11.020;
* J. Wallinga and M. Lipsitch, "How generation intervals shape the relationship between
  growth rates and reproductive numbers", Proc. R. Soc. B 274 (2007), 599–604, equations
  2.9 and 3.1.
-/

@[expose] public section

namespace WantedExt.Biology.TwoVariantLogisticWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Dynamics.Logistic
open MathlibExt.Biology.Epidemiology.EulerLotka

/-- Derived-variant prevalence under wild-type growth `r` and derived growth `r * (1 + s)`.
The initial wild-type and derived abundances are `N_D` and `N_G`, respectively. -/
noncomputable def derivedFrequency (N_D N_G r s t : ℝ) : ℝ :=
  N_G * Real.exp (r * (1 + s) * t) /
    (N_G * Real.exp (r * (1 + s) * t) + N_D * Real.exp (r * t))

/-- Bernoulli logistic-regression log-likelihood with slope `ρ`, intercept `a`, fixed sampling
times, and genotypes encoded by `true` for the derived variant and `false` for the wild type. -/
noncomputable def regressionLogLikelihood {n : ℕ} (ρ a : ℝ)
    (times : Fin n → ℝ) (y : Fin n → Bool) : ℝ :=
  ∑ i, ((if y i then 1 else 0) * Real.log (Real.sigmoid (a + ρ * times i)) +
    (1 - (if y i then 1 else 0)) * Real.log (1 - Real.sigmoid (a + ρ * times i)))

/-- The derived-variant frequency is positive when the initial abundances are positive. -/
private theorem freq_pos (N_D N_G r s t : ℝ) (hD : 0 < N_D) (hG : 0 < N_G) :
    0 < derivedFrequency N_D N_G r s t := by
  simp only [derivedFrequency]
  positivity

/-- The derived-variant frequency is below one when the initial abundances are positive. -/
private theorem freq_lt_one (N_D N_G r s t : ℝ) (hD : 0 < N_D) (hG : 0 < N_G) :
    derivedFrequency N_D N_G r s t < 1 := by
  simp only [derivedFrequency]
  have h2 : 0 < N_D * Real.exp (r * t) := by positivity
  rw [div_lt_one (by positivity)]
  linarith

/-- Splitting the derived growth exponential into the wild-type and relative parts. -/
private theorem exp_mul_exp_neg (r s t : ℝ) :
    Real.exp (r * (1 + s) * t) * Real.exp (-(r * s) * t) = Real.exp (r * t) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Closed form of the frequency through the selection product `r * s`, for positive
initial abundances. -/
private theorem freq_eq_inv (N_D N_G r s t : ℝ) (hD : 0 < N_D) (hG : 0 < N_G) :
    derivedFrequency N_D N_G r s t =
      1 / (1 + (N_D / N_G) * Real.exp (-(r * s) * t)) := by
  have hE := exp_mul_exp_neg r s t
  simp only [derivedFrequency]
  rw [← hE]
  have hG' : N_G ≠ 0 := hG.ne'
  have d1 : N_G * Real.exp (r * (1 + s) * t) +
      N_D * (Real.exp (r * (1 + s) * t) * Real.exp (-(r * s) * t)) ≠ 0 := by
    positivity
  have d2 : (1 : ℝ) + (N_D / N_G) * Real.exp (-(r * s) * t) ≠ 0 := by positivity
  field_simp [hG', d1, d2]

/-- The frequency is the logistic curve with rate `r * s`, capacity one and initial value
`N_G / (N_G + N_D)`, for positive initial abundances. -/
private theorem freq_eq_logistic (N_D N_G r s t : ℝ) (hD : 0 < N_D) (hG : 0 < N_G) :
    derivedFrequency N_D N_G r s t =
      logistic (r * s) 1 (N_G / (N_G + N_D)) t := by
  have hE3 : Real.exp (-(r * s) * t) = (Real.exp ((r * s) * t))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  rw [freq_eq_inv N_D N_G r s t hD hG, hE3]
  simp only [logistic]
  have hS : N_G + N_D ≠ 0 := (by positivity : (0 : ℝ) < N_G + N_D).ne'
  have hG' : N_G ≠ 0 := hG.ne'
  have hE4 : Real.exp ((r * s) * t) ≠ 0 := (Real.exp_pos _).ne'
  have hx₀ : 0 < N_G / (N_G + N_D) := div_pos hG (by positivity)
  have hx₁ : N_G / (N_G + N_D) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < N_G + N_D)]
    linarith
  have d1 : (1 : ℝ) + (N_D / N_G) * (Real.exp ((r * s) * t))⁻¹ ≠ 0 := by positivity
  have d2 : (0 : ℝ) < 1 + N_G / (N_G + N_D) * (Real.exp ((r * s) * t) - 1) :=
    logistic_denom_pos (r := r * s) (K := 1) (x₀ := N_G / (N_G + N_D)) (t := t)
      one_pos hx₀ (Or.inr hx₁)
  rw [div_eq_div_iff d1 d2.ne']
  field_simp [hS, hG', hE4]
  ring

/-- The log-odds of the frequency are affine in time with slope `r * s`, for positive
initial abundances. -/
private theorem freq_logodds (N_D N_G r s t : ℝ) (hD : 0 < N_D) (hG : 0 < N_G) :
    Real.log (derivedFrequency N_D N_G r s t /
      (1 - derivedFrequency N_D N_G r s t)) =
      Real.log (N_G / N_D) + (r * s) * t := by
  have hx₀ : 0 < N_G / (N_G + N_D) := div_pos hG (by positivity)
  have hx₁ : N_G / (N_G + N_D) < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < N_G + N_D)]
    linarith
  have hlogit := logit_logistic hx₀ hx₁ (r * s) t
  have hx_ratio : N_G / (N_G + N_D) / (1 - N_G / (N_G + N_D)) = N_G / N_D := by
    have hS : N_G + N_D ≠ 0 := (by positivity : (0 : ℝ) < N_G + N_D).ne'
    have hD' : N_D ≠ 0 := hD.ne'
    have h1x : (1 : ℝ) - N_G / (N_G + N_D) ≠ 0 := ne_of_gt (by linarith)
    field_simp
    rw [show N_G + N_D - N_G = N_D by ring, div_self hD']
  rw [freq_eq_logistic N_D N_G r s t hD hG, hlogit, hx_ratio]

/-- The frequency is the sigmoid of its log-odds, for positive initial abundances. -/
private theorem freq_eq_sigmoid (N_D N_G r s t : ℝ) (hD : 0 < N_D) (hG : 0 < N_G) :
    derivedFrequency N_D N_G r s t =
      Real.sigmoid (Real.log (N_G / N_D) + (r * s) * t) := by
  have hexp : Real.exp (-(Real.log (N_G / N_D) + (r * s) * t)) =
      (N_D / N_G) * Real.exp (-(r * s) * t) := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (div_pos hG hD)]
    rw [inv_div]
    have harg : -((r * s) * t) = -(r * s) * t := by ring
    rw [harg]
  rw [freq_eq_inv N_D N_G r s t hD hG, Real.sigmoid_def, one_div, hexp]

/-- Recentering the frequency at a reference time only changes the logistic intercept, for
positive initial abundances. -/
private theorem freq_recenter (N_D N_G r s t₀ t : ℝ) (hD : 0 < N_D) (hG : 0 < N_G) :
    derivedFrequency N_D N_G r s t =
      logistic (r * s) 1 (derivedFrequency N_D N_G r s t₀) (t - t₀) := by
  have hA4 : ∀ u, derivedFrequency N_D N_G r s u =
      logistic (r * s) 1 (N_G / (N_G + N_D)) u :=
    fun u => freq_eq_logistic N_D N_G r s u hD hG
  have hflow : Real.exp ((r * s) * (t - t₀)) * Real.exp ((r * s) * t₀) =
      Real.exp ((r * s) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hx₀ : 0 < N_G / (N_G + N_D) := div_pos hG (by positivity)
  have hx₁ : N_G / (N_G + N_D) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < N_G + N_D)]
    linarith
  have hy₀ : 0 < logistic (r * s) 1 (N_G / (N_G + N_D)) t₀ := by
    rw [← hA4 t₀]
    exact freq_pos N_D N_G r s t₀ hD hG
  have hy₁ : logistic (r * s) 1 (N_G / (N_G + N_D)) t₀ < 1 := by
    rw [← hA4 t₀]
    exact freq_lt_one N_D N_G r s t₀ hD hG
  have hD3 : (0 : ℝ) < 1 + logistic (r * s) 1 (N_G / (N_G + N_D)) t₀ *
      (Real.exp ((r * s) * (t - t₀)) - 1) := by
    have h1 : 0 < 1 - logistic (r * s) 1 (N_G / (N_G + N_D)) t₀ := by linarith
    have h2 : 0 < logistic (r * s) 1 (N_G / (N_G + N_D)) t₀ *
        Real.exp ((r * s) * (t - t₀)) := mul_pos hy₀ (Real.exp_pos _)
    have heq : 1 + logistic (r * s) 1 (N_G / (N_G + N_D)) t₀ *
        (Real.exp ((r * s) * (t - t₀)) - 1) =
        (1 - logistic (r * s) 1 (N_G / (N_G + N_D)) t₀) +
        logistic (r * s) 1 (N_G / (N_G + N_D)) t₀ * Real.exp ((r * s) * (t - t₀)) := by
      ring
    rw [heq]
    exact add_pos h1 h2
  rw [hA4 t, hA4 t₀]
  simp only [logistic] at hD3 ⊢
  rw [← hflow]
  have hS : N_G + N_D ≠ 0 := (by positivity : (0 : ℝ) < N_G + N_D).ne'
  have d1 : (0 : ℝ) < 1 + N_G / (N_G + N_D) *
      (Real.exp ((r * s) * (t - t₀)) * Real.exp ((r * s) * t₀) - 1) := by
    have h := logistic_denom_pos (r := r * s) (K := 1) (x₀ := N_G / (N_G + N_D)) (t := t)
      one_pos hx₀ (Or.inr hx₁)
    rwa [← hflow] at h
  have d2 : (0 : ℝ) < 1 + N_G / (N_G + N_D) * (Real.exp ((r * s) * t₀) - 1) :=
    logistic_denom_pos (r := r * s) (K := 1) (x₀ := N_G / (N_G + N_D)) (t := t₀)
      one_pos hx₀ (Or.inr hx₁)
  rw [div_eq_div_iff d1.ne' hD3.ne']
  field_simp [hS, d2.ne']
  have hX₀ : (N_G * Real.exp ((r * s) * t₀) + N_D) *
      (N_G * Real.exp ((r * s) * t₀) + N_D)⁻¹ = 1 :=
    mul_inv_cancel₀ (by positivity)
  linear_combination -hX₀

/-- Frequency trajectories identify the selection product `r * s`, for positive initial
abundances. -/
private theorem freq_eq_iff (N_D N_G r s r' s' : ℝ) (hD : 0 < N_D) (hG : 0 < N_G) :
    derivedFrequency N_D N_G r s = derivedFrequency N_D N_G r' s' ↔ r * s = r' * s' := by
  constructor
  · intro h
    have h1 := congrFun h 1
    have e1 := freq_logodds N_D N_G r s 1 hD hG
    have e2 := freq_logodds N_D N_G r' s' 1 hD hG
    rw [h1] at e1
    rw [e2] at e1
    linarith
  · intro hρ
    funext t
    rw [freq_eq_inv N_D N_G r s t hD hG, freq_eq_inv N_D N_G r' s' t hD hG, hρ]

/-- Joint likelihood of independent genotype samples for positive initial abundances: for
measurable, independent samples whose derived-variant probability equals prevalence, the
log of the joint observation probability is the Bernoulli sum, hence the
logistic-regression log-likelihood. -/
private theorem freq_joint (N_D N_G r s : ℝ) (hD : 0 < N_D) (hG : 0 < N_G)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (times : Fin n → ℝ) (Y : Fin n → Ω → Bool)
    (hMeas : ∀ i, Measurable (Y i)) (hIndep : iIndepFun Y μ)
    (hSample : ∀ i, μ.real {ω | Y i ω = true} =
      derivedFrequency N_D N_G r s (times i))
    (y : Fin n → Bool) :
    0 < μ.real {ω | ∀ i, Y i ω = y i} ∧
    Real.log (μ.real {ω | ∀ i, Y i ω = y i}) =
      (∑ i, ((if y i then 1 else 0) * Real.log (derivedFrequency N_D N_G r s (times i)) +
        (1 - (if y i then 1 else 0)) *
          Real.log (1 - derivedFrequency N_D N_G r s (times i)))) ∧
    ∀ t₀ : ℝ, Real.log (μ.real {ω | ∀ i, Y i ω = y i}) =
      regressionLogLikelihood (r * s)
        (Real.log (derivedFrequency N_D N_G r s t₀ /
          (1 - derivedFrequency N_D N_G r s t₀))) (fun i => times i - t₀) y := by
  have hmeas : ∀ i, ∀ b : Bool, MeasurableSet {ω | Y i ω = b} :=
    fun i b => hMeas i (measurableSet_singleton b)
  have hfalse : ∀ i, μ.real {ω | Y i ω = false} =
      1 - derivedFrequency N_D N_G r s (times i) := by
    intro i
    have hcompl : {ω | Y i ω = false} = {ω | Y i ω = true}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      cases Y i ω <;> simp
    rw [hcompl]
    have h := probReal_add_probReal_compl (μ := μ) (s := {ω | Y i ω = true}) (hmeas i true)
    rw [hSample i] at h
    linarith
  have hfac : ∀ i, 0 < μ.real {ω | Y i ω = y i} := by
    intro i
    cases y i
    · rw [hfalse i]
      have h := freq_lt_one N_D N_G r s (times i) hD hG
      linarith
    · rw [hSample i]
      exact freq_pos N_D N_G r s (times i) hD hG
  have hunion : {ω | ∀ i, Y i ω = y i} = ⋂ i, {ω | Y i ω = y i} := by
    ext ω
    simp
  have hμ : μ {ω | ∀ i, Y i ω = y i} = ∏ i, μ {ω | Y i ω = y i} := by
    rw [hunion]
    refine hIndep.meas_iInter (fun i => ⟨{y i}, measurableSet_singleton _, rfl⟩)
  have hreal : μ.real {ω | ∀ i, Y i ω = y i} = ∏ i, μ.real {ω | Y i ω = y i} := by
    have h := ENNReal.toReal_prod Finset.univ (fun i => μ {ω | Y i ω = y i})
    simp only [← measureReal_def] at h
    rw [measureReal_def, hμ]
    exact h
  have hlog : Real.log (∏ i, μ.real {ω | Y i ω = y i}) =
      ∑ i, Real.log (μ.real {ω | Y i ω = y i}) :=
    Real.log_prod (fun i _ => (hfac i).ne')
  have hlogeq : Real.log (μ.real {ω | ∀ i, Y i ω = y i}) =
      (∑ i, ((if y i then 1 else 0) * Real.log (derivedFrequency N_D N_G r s (times i)) +
        (1 - (if y i then 1 else 0)) *
          Real.log (1 - derivedFrequency N_D N_G r s (times i)))) := by
    rw [hreal, hlog]
    apply Finset.sum_congr rfl
    intro i _
    cases y i
    · rw [hfalse i]
      simp
    · rw [hSample i]
      simp
  refine ⟨by rw [hreal]; exact Finset.prod_pos (fun i _ => hfac i), hlogeq, ?_⟩
  intro t₀
  have ha0 := freq_logodds N_D N_G r s t₀ hD hG
  have hsig : ∀ i, Real.sigmoid (Real.log (derivedFrequency N_D N_G r s t₀ /
      (1 - derivedFrequency N_D N_G r s t₀)) + (r * s) * (times i - t₀)) =
      derivedFrequency N_D N_G r s (times i) := by
    intro i
    rw [ha0]
    have harg : Real.log (N_G / N_D) + (r * s) * t₀ + (r * s) * (times i - t₀) =
        Real.log (N_G / N_D) + (r * s) * (times i) := by ring
    rw [harg]
    exact (freq_eq_sigmoid N_D N_G r s (times i) hD hG).symm
  rw [hlogeq]
  simp only [regressionLogLikelihood]
  apply Finset.sum_congr rfl
  intro i _
  rw [hsig i]

/-- The mean of the exponential law with rate `τ⁻¹` is `τ`, for `τ > 0`. -/
private theorem integral_expMeasure_inv (τ : ℝ) (hτ : 0 < τ) :
    (∫ a : ℝ, a ∂expMeasure τ⁻¹) = τ := by
  rw [expMeasure]
  have hfun : (fun a : ℝ => a) = fun x => x ^ 1 * Real.exp (-(0 * x)) := by
    funext x
    simp
  rw [hfun]
  have h := integral_pow_mul_exp_neg_mul_gammaMeasure (a := 1) (b := τ⁻¹) (c := 0)
    one_pos (inv_pos.mpr hτ) (by positivity) 1
  rw [h]
  have hA : (ascPochhammer ℝ 1).eval (1 : ℝ) = 1 := by simp
  have hexp : (1 : ℝ) + ((1 : ℕ) : ℝ) = 2 := by norm_num
  rw [hA, one_mul, add_zero, Real.rpow_one, hexp, Real.rpow_two]
  rw [pow_two, div_eq_iff (by positivity : (0 : ℝ) < τ⁻¹ * τ⁻¹).ne']
  have hcancel : τ * (τ⁻¹ * τ⁻¹) = τ⁻¹ := by
    rw [← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
  exact hcancel.symm

/-- Positive initial abundances with exponential growth rates `r` and `r * (1 + s)` give a
logistic derived-variant frequency with capacity one, initial frequency `N_G / (N_G + N_D)`,
and slope `ρ = r * s`. Frequencies stay strictly between zero and one, their log-odds are
affine in time, and changing the reference time changes only the intercept.

For a finite collection of measurable, independent genotype samples at fixed times, with
derived-variant sampling probability equal to prevalence, the log of the joint observation
probability is the displayed Bernoulli sum and the logistic-regression log-likelihood.
Independence is an explicit sampling-model assumption needed for the joint likelihood.

Frequency trajectories identify `ρ`, while distinct pairs `(r, s)` can give the same
trajectory. Recovering `s = ρ / r` uses an externally supplied nonzero `r`. For a supplied
profile-likelihood interval `Iρ` and plausible external growth-rate range `Ir`, the compatible
selection coefficients are all quotients `ρ' / r'` with `ρ' ∈ Iρ`, `r' ∈ Ir`, and `r' ≠ 0`.
This is a projection of the supplied uncertainty sets, without a confidence-coverage claim.

The reproduction number is governed by Euler–Lotka when the generation-interval law is a
probability measure with a finite exponential moment at `-r`. An exponential interval of
mean `τ > 0` gives `R = 1 + r * τ` when `-1 < r * τ`; a fixed interval with the same mean
gives `R = exp (r * τ)`, a different value when `r ≠ 0`. Thus the mean alone does not determine
the conversion. No sign restriction is imposed on the real growth rates or on `s`.

Sources: E. Volz, V. Hill, J. T. McCrone et al., "Evaluating the effects of SARS-CoV-2 spike
mutation D614G on transmissibility and pathogenicity", Cell 184 (2021), 64–75, Methods
("Logistic growth model") and Table 1, https://doi.org/10.1016/j.cell.2020.11.020;
J. Wallinga and M. Lipsitch, "How generation intervals shape the relationship between growth
rates and reproductive numbers", Proc. R. Soc. B 274 (2007), 599–604, equations 2.9 and 3.1. -/
public theorem two_variant_logistic_replacement (N_D N_G r s : ℝ)
    (hD : 0 < N_D) (hG : 0 < N_G) :
    (∀ t : ℝ,
      0 < derivedFrequency N_D N_G r s t ∧
      derivedFrequency N_D N_G r s t < 1 ∧
      derivedFrequency N_D N_G r s t =
        1 / (1 + (N_D / N_G) * Real.exp (-(r * s) * t)) ∧
      derivedFrequency N_D N_G r s t =
        logistic (r * s) 1 (N_G / (N_G + N_D)) t ∧
      Real.log (derivedFrequency N_D N_G r s t /
        (1 - derivedFrequency N_D N_G r s t)) = Real.log (N_G / N_D) + (r * s) * t ∧
      derivedFrequency N_D N_G r s t = Real.sigmoid (Real.log (N_G / N_D) + (r * s) * t)) ∧
    (∀ t₀ t : ℝ, derivedFrequency N_D N_G r s t =
      logistic (r * s) 1 (derivedFrequency N_D N_G r s t₀) (t - t₀)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (times : Fin n → ℝ) (Y : Fin n → Ω → Bool)
      (hMeas : ∀ i, Measurable (Y i)) (hIndep : iIndepFun Y μ)
      (hSample : ∀ i, μ.real {ω | Y i ω = true} = derivedFrequency N_D N_G r s (times i)),
      ∀ y : Fin n → Bool,
        0 < μ.real {ω | ∀ i, Y i ω = y i} ∧
        Real.log (μ.real {ω | ∀ i, Y i ω = y i}) =
          (∑ i, ((if y i then 1 else 0) * Real.log (derivedFrequency N_D N_G r s (times i)) +
            (1 - (if y i then 1 else 0)) *
              Real.log (1 - derivedFrequency N_D N_G r s (times i)))) ∧
        ∀ t₀ : ℝ, Real.log (μ.real {ω | ∀ i, Y i ω = y i}) =
          regressionLogLikelihood (r * s)
            (Real.log (derivedFrequency N_D N_G r s t₀ /
              (1 - derivedFrequency N_D N_G r s t₀))) (fun i => times i - t₀) y) ∧
    (∀ r' s' : ℝ,
      (derivedFrequency N_D N_G r s = derivedFrequency N_D N_G r' s' ↔ r * s = r' * s')) ∧
    (∃ r' s' : ℝ, (r' ≠ r ∨ s' ≠ s) ∧
      derivedFrequency N_D N_G r s = derivedFrequency N_D N_G r' s') ∧
    (∀ (hr : r ≠ 0) (ρ : ℝ), (ρ = r * s ↔ s = ρ / r)) ∧
    (∀ Iρ Ir : Set ℝ,
      {s' : ℝ | ∃ r' ∈ Ir, r' ≠ 0 ∧ r' * s' ∈ Iρ} =
        {s' : ℝ | ∃ ρ' ∈ Iρ, ∃ r' ∈ Ir, r' ≠ 0 ∧ s' = ρ' / r'}) ∧
    (∀ (g : Measure ℝ) [IsProbabilityMeasure g] (R : ℝ)
      (hint : Integrable (fun a : ℝ => Real.exp (-r * a)) g),
      ((∀ t : ℝ, Real.exp (r * t) = R * ∫ a, Real.exp (r * (t - a)) ∂g) ↔
        R = reproductionNumber g r)) ∧
    (∀ (τ : ℝ) (hτ : 0 < τ) (hrτ : -1 < r * τ),
      (∫ a : ℝ, a ∂expMeasure τ⁻¹) = τ ∧
      (∫ a : ℝ, a ∂Measure.dirac τ) = τ ∧
      reproductionNumber (expMeasure τ⁻¹) r = 1 + r * τ ∧
      reproductionNumber (Measure.dirac τ) r = Real.exp (r * τ) ∧
      (r ≠ 0 → reproductionNumber (expMeasure τ⁻¹) r ≠
        reproductionNumber (Measure.dirac τ) r))
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact ⟨freq_pos N_D N_G r s t hD hG, freq_lt_one N_D N_G r s t hD hG,
      freq_eq_inv N_D N_G r s t hD hG, freq_eq_logistic N_D N_G r s t hD hG,
      freq_logodds N_D N_G r s t hD hG, freq_eq_sigmoid N_D N_G r s t hD hG⟩
  · intro t₀ t
    exact freq_recenter N_D N_G r s t₀ t hD hG
  · intro Ω _ μ _ n times Y hMeas hIndep hSample y
    exact freq_joint N_D N_G r s hD hG μ n times Y hMeas hIndep hSample y
  · intro r' s'
    exact freq_eq_iff N_D N_G r s r' s' hD hG
  · rcases eq_or_ne r 0 with rfl | hr
    · exact ⟨0, s + 1, Or.inr (lt_add_one s).ne',
        (freq_eq_iff N_D N_G 0 s 0 (s + 1) hD hG).mpr (by ring)⟩
    · refine ⟨2 * r, s / 2, Or.inl ?_,
        (freq_eq_iff N_D N_G r s (2 * r) (s / 2) hD hG).mpr (by ring)⟩
      intro h
      apply hr
      linarith
  · intro hr ρ
    constructor
    · intro hρ
      rw [hρ]
      have hcancel : r * s / r = s := by
        rw [div_eq_iff hr]
        ring
      exact hcancel.symm
    · intro hs
      rw [hs]
      have heq : r * (ρ / r) = r * ρ / r := by ring
      have hcancel : r * (ρ / r) = ρ := by
        rw [heq, div_eq_iff hr]
        ring
      exact hcancel.symm
  · intro Iρ Ir
    ext s'
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r', hr'Ir, hr'ne, hmem⟩
      have hcancel : r' * s' / r' = s' := by
        rw [div_eq_iff hr'ne]
        ring
      exact ⟨r' * s', hmem, r', hr'Ir, hr'ne, hcancel.symm⟩
    · rintro ⟨ρ', hρ', r', hr'Ir, hr'ne, rfl⟩
      have heq : r' * (ρ' / r') = r' * ρ' / r' := by ring
      have hcancel : r' * (ρ' / r') = ρ' := by
        rw [heq, div_eq_iff hr'ne]
        ring
      refine ⟨r', hr'Ir, hr'ne, ?_⟩
      rw [hcancel]
      exact hρ'
  · intro g _ R hint
    simpa only [one_mul] using renewal_exp_iff_reproductionNumber g R one_ne_zero hint
  · intro τ hτ hrτ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact integral_expMeasure_inv τ hτ
    · exact integral_dirac _ _
    · exact reproductionNumber_expMeasure hτ hrτ
    · exact reproductionNumber_dirac r τ
    · intro hr0
      rw [reproductionNumber_expMeasure hτ hrτ, reproductionNumber_dirac r τ]
      have hne : r * τ ≠ 0 := mul_ne_zero hr0 hτ.ne'
      exact ne_of_lt (by linarith [Real.add_one_lt_exp hne])

end WantedExt.Biology.TwoVariantLogisticWanted
