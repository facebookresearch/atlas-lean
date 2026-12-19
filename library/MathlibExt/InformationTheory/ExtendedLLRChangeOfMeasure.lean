/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Change of measure for the extended log-likelihood ratio

For probability measures $P$ and $Q$ with densities $p$ and $q$ with respect to a measure $\mu$,
the extended log-likelihood ratio $T$ of $P$ against $Q$ is $\log_b (p / q)$ where both densities
are positive, $+\infty$ where only $p$ is positive, $-\infty$ where only $q$ is positive, and $0$
where both vanish. Integrals under $Q$ over the set where $T > -\infty$ are integrals under $P$
weighted by $b^{-T}$, and symmetrically with $P$ and $Q$ exchanged.

## Main statements

* `InformationTheory.extendedLLR_change_of_measure`: the two change-of-measure identities for
  functions with values in $[0, +\infty]$.

## Implementation notes

The densities are functions with values in `ℝ≥0`, the ratio $T$ takes values in `EReal`, and the
exponential to base $b$ of an extended real $t$ is `EReal.exp (t * Real.log b)`, which is $0$ at
$-\infty$ and $\infty$ at $+\infty$. Integrals are `MeasureTheory.lintegral`.

## References

* [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*
  (§14.2)][polyanskiy2024itbook]
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace InformationTheory

/-- **Change of measure for the extended log-likelihood ratio.** Let $\mathcal X$ be a measurable
space, let $P$ and $Q$ be probability measures on $\mathcal X$, and let $\mu$ be a σ-finite measure
on $\mathcal X$. Let $p, q : \mathcal X \to [0, \infty)$ be measurable functions with
$P(E) = \int_E p \, d\mu$ and $Q(E) = \int_E q \, d\mu$ for every measurable set
$E \subseteq \mathcal X$, so that $P \ll \mu$ and $Q \ll \mu$. Fix a real number $b > 1$, write
$\log_b$ for the logarithm to base $b$, and let $\exp_b : [-\infty, +\infty] \to [0, +\infty]$ be
given by $\exp_b(t) = e^{t \ln b} = b^t$ for real $t$, $\exp_b(-\infty) = 0$ and
$\exp_b(+\infty) = +\infty$. The extended log-likelihood ratio of $P$ against $Q$, for these $p$ and
$q$, is the function $T : \mathcal X \to [-\infty, +\infty]$ given by
$$T(x) = \begin{cases} \log_b \dfrac{p(x)}{q(x)}, & p(x) > 0 \text{ and } q(x) > 0, \\ +\infty,
& p(x) > 0 \text{ and } q(x) = 0, \\ -\infty, & p(x) = 0 \text{ and } q(x) > 0, \\ 0,
& p(x) = q(x) = 0. \end{cases}$$
Then for every measurable function $h : \mathcal X \to [0, +\infty]$,
$$\int h \, 1\{T > -\infty\} \, dQ = \int h \exp_b(-T) \, dP \qquad \text{and} \qquad
\int h \, 1\{T < +\infty\} \, dP = \int h \exp_b(T) \, dQ,$$
where the integrals are integrals of functions with values in $[0, +\infty]$ and products in
$[0, +\infty]$ take $0 \cdot (+\infty) = 0$. The hypotheses that $P$ and $Q$ are probability
measures, that $\mu$ is σ-finite and that $h$ is measurable are kept from the setting this
statement follows: the source's $P$ and $Q$ are probability distributions, and for a σ-finite
$\mu$ the densities $p$ and $q$ exist by the Radon–Nikodym theorem.

Source claims: When $P \ll Q$, the extended log-likelihood ratio agrees with $\log \frac{dP}{dQ}$ at
$P$-almost every and at $Q$-almost every point ([Y. Polyanskiy and Y. Wu, *Information Theory: From
Coding to Learning* (§14.2, p. 281)][polyanskiy2024itbook]).

Sources: [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning* (§14.2, Definition
14.4, p. 280, and Theorem 14.6, part 1, (14.5) and (14.6), with its proof, pp. 281–282; the function
$\operatorname{Log}$, (2.10), p. 25; notation, p. 1)][polyanskiy2024itbook], with the page numbers
of the authors' prepublication copy of 16 August 2024, define the extended log-likelihood ratio for
densities with respect to a dominating measure and state and prove both identities for every
real-valued $h$, with logarithms and exponentials to a generic common base and $\exp(-\infty) = 0$,
$\exp(+\infty) = +\infty$. The σ-finiteness of $\mu$, the base $b > 1$ and the restriction to $h$
with values in $[0, +\infty]$ are this statement's conventions. The book's published edition
(Cambridge University Press, 2025, doi:10.1017/9781108966351) was not checked against these locators
(not read; unverified). -/
theorem extendedLLR_change_of_measure {X : Type*} [MeasurableSpace X] (P Q μ : Measure X)
    [_hP : IsProbabilityMeasure P] [_hQ : IsProbabilityMeasure Q] [_hμ : SigmaFinite μ]
    (p q : X → ℝ≥0) (hp : Measurable p) (hq : Measurable q)
    (hPp : ∀ s, MeasurableSet s → P s = ∫⁻ x in s, (p x : ℝ≥0∞) ∂μ)
    (hQq : ∀ s, MeasurableSet s → Q s = ∫⁻ x in s, (q x : ℝ≥0∞) ∂μ)
    (b : ℝ) (hb : 1 < b) (h : X → ℝ≥0∞) (_hh : Measurable h) :
    let T : X → EReal := fun x =>
      if 0 < p x then
        if 0 < q x then ((Real.logb b ((p x : ℝ) / (q x : ℝ)) : ℝ) : EReal) else ⊤
      else if 0 < q x then ⊥ else 0
    let expb : EReal → ℝ≥0∞ := fun t => EReal.exp (t * (Real.log b : EReal))
    ∫⁻ x, {x | ⊥ < T x}.indicator h x ∂Q = ∫⁻ x, h x * expb (-T x) ∂P ∧
      ∫⁻ x, {x | T x < ⊤}.indicator h x ∂P = ∫⁻ x, h x * expb (T x) ∂Q := by
  intro T expb
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hlogbE : (0 : EReal) < (Real.log b : EReal) := by exact_mod_cast hlogb
  have hP : P = μ.withDensity (fun x => (p x : ℝ≥0∞)) :=
    Measure.ext fun s hs => by rw [hPp s hs, withDensity_apply _ hs]
  have hQ : Q = μ.withDensity (fun x => (q x : ℝ≥0∞)) :=
    Measure.ext fun s hs => by rw [hQq s hs, withDensity_apply _ hs]
  have hp' : Measurable fun x => (p x : ℝ≥0∞) := hp.coe_nnreal_ennreal
  have hq' : Measurable fun x => (q x : ℝ≥0∞) := hq.coe_nnreal_ennreal
  have hfin : ∀ (f : X → ℝ≥0), ∀ᵐ x ∂μ, (f x : ℝ≥0∞) < ∞ :=
    fun f => ae_of_all _ fun x => ENNReal.coe_lt_top
  -- the value of `expb (±T x)` where both densities are positive
  have hexp : ∀ x, 0 < p x → 0 < q x →
      expb (-T x) = (q x : ℝ≥0∞) / p x ∧ expb (T x) = (p x : ℝ≥0∞) / q x := by
    intro x hpx hqx
    have hpr : (0 : ℝ) < p x := hpx
    have hqr : (0 : ℝ) < q x := hqx
    have key : ∀ r : ℝ, 0 < r → Real.logb b r * Real.log b = Real.log r := fun r _ => by
      rw [Real.logb, div_mul_cancel₀ _ hlogb.ne']
    simp only [T, expb, hpx, hqx, ↓reduceIte]
    constructor
    · rw [← EReal.coe_neg, ← EReal.coe_mul, EReal.exp_coe, neg_mul, key _ (div_pos hpr hqr),
        Real.exp_neg, Real.exp_log (div_pos hpr hqr), inv_div,
        ENNReal.ofReal_div_of_pos hpr]
      simp
    · rw [← EReal.coe_mul, EReal.exp_coe, key _ (div_pos hpr hqr),
        Real.exp_log (div_pos hpr hqr), ENNReal.ofReal_div_of_pos hqr]
      simp
  rw [hP, hQ, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hp' (hfin p),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hq' (hfin q),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hp' (hfin p),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hq' (hfin q)]
  constructor
  · refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]
    by_cases hpx : 0 < p x <;> by_cases hqx : 0 < q x
    · rw [(hexp x hpx hqx).1, Set.indicator_of_mem (by simp [T, hpx, hqx])]
      rw [mul_comm (h x), ← mul_assoc, ENNReal.mul_div_cancel (by simpa using hpx.ne')
        ENNReal.coe_ne_top]
    · have hq0 : q x = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hqx)
      have : expb (-T x) = 0 := by
        simp only [T, expb, hpx, hqx, ↓reduceIte, EReal.neg_top,
          EReal.bot_mul_of_pos hlogbE, EReal.exp_bot]
      simp [hq0, this]
    · have hp0 : p x = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hpx)
      rw [Set.indicator_of_notMem (by simp [T, hpx, hqx])]
      simp [hp0]
    · have hp0 : p x = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hpx)
      have hq0 : q x = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hqx)
      simp [hp0, hq0]
  · refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]
    by_cases hpx : 0 < p x <;> by_cases hqx : 0 < q x
    · rw [(hexp x hpx hqx).2, Set.indicator_of_mem (by simp [T, hpx, hqx])]
      rw [mul_comm (h x), ← mul_assoc, ENNReal.mul_div_cancel (by simpa using hqx.ne')
        ENNReal.coe_ne_top]
    · have hq0 : q x = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hqx)
      rw [Set.indicator_of_notMem (by simp [T, hpx, hqx])]
      simp [hq0]
    · have hp0 : p x = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hpx)
      have : expb (T x) = 0 := by
        simp only [T, expb, hpx, hqx, ↓reduceIte,
          EReal.bot_mul_of_pos hlogbE, EReal.exp_bot]
      simp [hp0, this]
    · have hp0 : p x = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hpx)
      have hq0 : q x = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hqx)
      simp [hp0, hq0]

end InformationTheory
