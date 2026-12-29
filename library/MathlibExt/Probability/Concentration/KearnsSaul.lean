/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import MathlibExt.Probability.Concentration.BernoulliSubGaussian

/-!
# The Kearns–Saul inequality for a centered Bernoulli variable

`ProbabilityTheory.kearnsSaul` bounds the two-term exponential sum.
`ProbabilityTheory.HasLaw.hasSubgaussianMGF_bernoulli_iff` characterizes all sub-Gaussian
variance proxies of the centered variable under any realization of the Bernoulli law.
-/

open MeasureTheory Real Set MathlibExt.Probability.BernoulliSubGaussian
open scoped NNReal

namespace ProbabilityTheory

/-- **Bernoulli variance proxy.** For $0 \le p \le 1$ set
$\sigma^2(p) = (1-2p)/(2\log((1-p)/p))$ away from $p=1/2$, and $\sigma^2(1/2)=1/4$.
At $p=0$ and $p=1$ the formula gives zero with the conventions $x/0=0$ and $\log 0=0$.

Source: M. Kearns and L. Saul, Large deviation methods for approximate probabilistic inference
(UAI 1998) (not read; unverified). -/
@[expose] public noncomputable def bernoulliVarianceProxy (p : unitInterval) : ℝ≥0 :=
  NNReal.mk (bernoulliProxy p) (mgf_le p.property.1 p.property.2).1

/-- **Kearns–Saul inequality.** For every $p \in [0,1]$ and $t \in \mathbb R$,

$$
p e^{t(1-p)} + (1-p)e^{-tp} \le \exp\!\left(\frac{\sigma^2(p)t^2}{2}\right),
$$

where $\sigma^2(p) = (1-2p)/(2\log((1-p)/p))$ for $0<p<1$ with $p\ne 1/2$,
$\sigma^2(1/2)=1/4$, and $\sigma^2(0)=\sigma^2(1)=0$.

Source: For the proof, see Berend and Kontorovich, *On the concentration of the missing mass*,
Electron. Commun. Probab. 18 (2013), Theorem 4.

Source: M. Kearns and L. Saul, Large deviation methods for approximate probabilistic inference
(UAI 1998) (not read; unverified). -/
public theorem kearnsSaul {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    p * exp (t * (1 - p)) + (1 - p) * exp (t * -p) ≤
      exp (bernoulliVarianceProxy ⟨p, hp⟩ * t ^ 2 / 2) := by
  rw [mul_neg]
  exact (mgf_le hp.1 hp.2).2 t

/-- **Optimal sub-Gaussian variance proxy for a centered Bernoulli variable.** Let $X$ be a real
random variable with law $p\delta_1+(1-p)\delta_0$ for $0\le p\le 1$. For $c\ge 0$, the variables
$e^{t(X-p)}$ are integrable with $\mathbb E[e^{t(X-p)}]\le e^{ct^2/2}$ for every real $t$ if and
only if $c\ge \sigma^2(p)$. Here $\sigma^2(p)=(1-2p)/(2\log((1-p)/p))$ for $0<p<1$ with
$p\ne 1/2$, $\sigma^2(1/2)=1/4$, and $\sigma^2(0)=\sigma^2(1)=0$.

Source: derived here from the Kearns–Saul inequality and the optimality of the Bernoulli
sub-Gaussian variance proxy. -/
public theorem HasLaw.hasSubgaussianMGF_bernoulli_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Ω → ℝ} {p : unitInterval} (hX : HasLaw X (bernoulliMeasure 1 0 p) μ)
    {c : ℝ≥0} :
    HasSubgaussianMGF (fun ω ↦ X ω - p) c μ ↔ bernoulliVarianceProxy p ≤ c := by
  have hm (t : ℝ) : mgf (fun ω ↦ X ω - p) μ t =
      p * exp (t * (1 - p)) + (1 - p) * exp (t * -(p : ℝ)) := by
    simpa only [mgf, Function.comp_apply, integral_bernoulliMeasure, smul_eq_mul, zero_sub]
      using hX.integral_comp (f := fun x ↦ exp (t * (x - p))) (by fun_prop)
  constructor
  · intro hc
    change bernoulliProxy p ≤ (c : ℝ)
    rcases (unitInterval.nonneg p).eq_or_lt with h0 | h0
    · simp [← h0, bernoulliProxy]
    rcases (unitInterval.le_one p).eq_or_lt with h1 | h1
    · simp [h1, bernoulliProxy]
    refine (bernoulliProxy_le_of_mgf_le h0 h1).2 c fun t ↦ ?_
    simpa only [hm, mul_neg] using hc.mgf_le t
  · intro hc
    refine ⟨fun t ↦ hX.integrable_fun_comp (f := fun x ↦ exp (t * (x - p)))
      (integrable_bernoulliMeasure _ _ _ _), fun t ↦ ?_⟩
    rw [hm]
    refine (kearnsSaul p.property t).trans (exp_le_exp.mpr ?_)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hc) (sq_nonneg _)) (by norm_num)

end ProbabilityTheory
