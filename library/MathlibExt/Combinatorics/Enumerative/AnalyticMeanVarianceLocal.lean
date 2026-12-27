/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import MathlibExt.Combinatorics.Enumerative.AnalyticMeanVariance
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Logarithmic derivatives and local probability generating functions

`deriv_log_comp_exp_div` computes the two derivatives, and `analyticMean_analyticVariance_pgf`
identifies the moments for the function defined by the generating series. Here the same function
`f` occurs throughout, and only its values near `1` have to agree with the series.
-/

namespace MetaMathlibExt

open Complex Filter MeasureTheory ProbabilityTheory Topology

/-- **Logarithmic mean and variance coefficients.** Suppose $f : \mathbb{C} \to \mathbb{C}$ is
holomorphic at $1$ and $f(1) \ne 0$. Set $L(s) = \operatorname{Log}(f(e^s)/f(1))$ using the
principal logarithm. Then $L(0)=0$, and its first two complex derivatives at zero are
$m(f)=f'(1)/f(1)$ and $v(f)=(f''(1)+f'(1))/f(1)-m(f)^2$, respectively.

For any measurable $X : \Omega \to \mathbb{N}$ on a probability space $(\Omega,\mu)$, if
$\sum_{n\ge 0}\mu(X=n)z^n$ converges to $f(z)$ throughout some neighbourhood of $1$, then
$m(f)=\mathbb{E}_\mu[X]$ and $v(f)=\operatorname{Var}_\mu(X)$.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§IX.5, Eq. (27) and the
following paragraph, p. 645; Note IX.21, p. 647)][flajolet2009analytic] gives the formulas
for the mean and variance of a probability generating function on p. 645. Note IX.21 gives
the derivatives of the unnormalised logarithm. Here we derive the corresponding identities
for the normalised principal logarithm, including $L(0)=0$, and show that agreement with
the generating series near $1$ suffices for the moment formulas. -/
public theorem analyticMean_analyticVariance_local_pgf {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 1) (h1 : f 1 ≠ 0) :
    let L : ℂ → ℂ := fun s => log (f (exp s) / f 1)
    L 0 = 0 ∧ HasDerivAt L (analyticMean f) 0 ∧ HasDerivAt (deriv L) (analyticVariance f) 0 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℕ),
        Measurable X →
        (∀ᶠ z in 𝓝 (1 : ℂ), HasSum (fun n => (μ.real (X ⁻¹' {n}) : ℂ) * z ^ n) (f z)) →
        analyticMean f = ((∫ ω, (X ω : ℝ) ∂μ) : ℂ) ∧
          analyticVariance f = (variance (fun ω => (X ω : ℝ)) μ : ℂ) := by
  intro L
  -- Normalization puts the logarithm's argument at 1, inside its analytic domain.
  have hcomp : AnalyticAt ℂ (fun s => f (exp s)) 0 :=
    hf.comp_of_eq analyticAt_cexp exp_zero
  have hL : AnalyticAt ℂ L 0 :=
    (hcomp.div_const (c := f 1)).clog (by simp [div_self h1])
  obtain ⟨hm, hv⟩ := deriv_log_comp_exp_div hf h1
  refine ⟨by simp [L, div_self h1], ?_, ?_, ?_⟩
  · rw [← hm]
    exact hL.differentiableAt.hasDerivAt
  · rw [← hv]
    exact hL.deriv.differentiableAt.hasDerivAt
  intro Ω _ μ _ X hX hseries
  -- A real point just to the right of 1 supplies the exponential moment.
  have hreal : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (continuous_ofReal.tendsto (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  obtain ⟨r, hs, hr⟩ := ((hreal.eventually hseries).and eventually_mem_nhdsWithin).exists
  have hsum : Summable fun n => μ.real (X ⁻¹' {n}) * r ^ n := by
    apply Complex.summable_ofReal.mp
    simpa only [ofReal_mul, ofReal_pow] using hs.summable
  -- Only the germ of the series at 1 enters either logarithmic coefficient.
  let g : ℂ → ℂ := fun z => ∑' n, (μ.real (X ⁻¹' {n}) : ℂ) * z ^ n
  have hfg : f =ᶠ[𝓝 1] g := hseries.mono fun _ hz => hz.tsum_eq.symm
  unfold analyticMean analyticVariance
  rw [hfg.eq_of_nhds, hfg.deriv_eq, hfg.deriv.deriv_eq]
  rw [integral_complex_ofReal]
  exact (analyticMean_analyticVariance_pgf hX hr hsum).2.2

end MetaMathlibExt
