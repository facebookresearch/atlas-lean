/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Finance.BlackScholes
import MathlibExt.Probability.Distributions.GaussianCdf

/-!
# The Black-Scholes call price at maturity

As the time to maturity decreases to `0`, the Black-Scholes call price tends to the call payoff
`max (s - K) 0`. This is a limit of the formula function; no stochastic limit theorem is claimed.

## Main results

* `tendsto_blackScholesCall_maturity`: the limit of the call price as `t` increases to `T`.
-/

namespace MathlibExt.Probability.Finance.BlackScholesMaturityLimit

open Filter MathlibExt.Probability.Finance.BlackScholes ProbabilityTheory Real Topology

/-- As the time to maturity `τ` decreases to `0`, the call price tends to the payoff, for any
interest rate. -/
private lemma tendsto_blackScholesCall_nhdsGT_zero {s K r σ : ℝ} (hs : 0 < s) (hK : 0 < K)
    (hσ : 0 < σ) :
    Tendsto (fun τ => blackScholesCall s K r σ τ) (𝓝[>] 0) (𝓝 (max (s - K) 0)) := by
  have hsqrt : Tendsto (fun τ : ℝ => √τ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun τ : ℝ => (√τ)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp <| tendsto_nhdsWithin_iff.2
      ⟨hsqrt, eventually_of_mem self_mem_nhdsWithin fun τ hτ => Real.sqrt_pos.2 hτ⟩
  have hsmall (c : ℝ) : Tendsto (fun τ : ℝ => c * √τ) (𝓝[>] 0) (𝓝 0) := by
    simpa using hsqrt.const_mul c
  -- Both `d₁` and `d₂` are `(log (s / K) / σ) / √τ` plus a multiple of `√τ`.
  have hd1 : (fun τ => log (s / K) / σ * (√τ)⁻¹ + (r + σ ^ 2 / 2) / σ * √τ) =ᶠ[𝓝[>] 0]
      fun τ => d1 s K r σ τ := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ0 : √τ ≠ 0 := (Real.sqrt_pos.2 hτ).ne'
    have hsq : √τ ^ 2 = τ := Real.sq_sqrt (le_of_lt hτ)
    rw [d1]
    field_simp
    rw [hsq]
    ring
  have hd2 : (fun τ => log (s / K) / σ * (√τ)⁻¹ + ((r + σ ^ 2 / 2) / σ - σ) * √τ) =ᶠ[𝓝[>] 0]
      fun τ => d2 s K r σ τ := by
    filter_upwards [hd1] with τ hτ
    rw [d2, ← hτ]
    ring
  -- So `Φ(d₁)` and `Φ(d₂)` have the same limit `a`, and the price tends to `(s - K) * a`.
  have hprice {l : Filter ℝ} {a : ℝ}
      (hl : ∀ f : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝 0) →
        Tendsto (fun τ => log (s / K) / σ * (√τ)⁻¹ + f τ) (𝓝[>] 0) l)
      (ha : Tendsto (cdf (gaussianReal 0 1)) l (𝓝 a)) :
      Tendsto (fun τ => blackScholesCall s K r σ τ) (𝓝[>] 0) (𝓝 ((s - K) * a)) := by
    have hexp : Tendsto (fun τ : ℝ => K * exp (-(r * τ))) (𝓝[>] 0) (𝓝 K) := by
      have h : Continuous fun τ : ℝ => K * exp (-(r * τ)) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [sub_mul]
    exact ((ha.comp ((hl _ (hsmall _)).congr' hd1)).const_mul s).sub
      (hexp.mul (ha.comp ((hl _ (hsmall _)).congr' hd2)))
  rcases lt_trichotomy s K with h | rfl | h
  · have hneg : log (s / K) / σ < 0 :=
      div_neg_of_neg_of_pos (log_neg (div_pos hs hK) ((div_lt_one hK).2 h)) hσ
    simpa [max_eq_right (sub_neg.2 h).le] using hprice
      (fun f hf => (hinv.const_mul_atTop_of_neg hneg).atBot_add hf) (tendsto_cdf_atBot _)
  · simpa using hprice (l := 𝓝 0) (fun f hf => by simpa [div_self hs.ne'] using hf)
      ((continuous_cdf_gaussianReal (μ := 0) (v := 1) one_ne_zero).tendsto 0)
  · have hpos : 0 < log (s / K) / σ := div_pos (log_pos ((one_lt_div hK).2 h)) hσ
    simpa [max_eq_left (sub_pos.2 h).le] using hprice
      (fun f hf => (hinv.const_mul_atTop hpos).atTop_add hf) (tendsto_cdf_atTop _)

/-- **The Black–Scholes call price tends to the call payoff at maturity.** Let $K > 0$,
$\sigma > 0$, $T > 0$, $r > 0$ and $s > 0$. For $0 \le t < T$ let $C(t, s)$ be the Black–Scholes
call price (`blackScholesCall`) with spot $s$, strike $K$, interest rate $r$, volatility $\sigma$
and time to maturity $T - t$:
$$C(t, s) = s\,\Phi(d_1) - K e^{-r(T-t)}\,\Phi(d_2), \qquad
d_1 = \frac{\log(s/K) + (r + \sigma^2/2)(T-t)}{\sigma\sqrt{T-t}}, \qquad
d_2 = d_1 - \sigma\sqrt{T-t},$$
where $\Phi$ is the standard normal cumulative distribution function. Then $C(t, s)$ tends to
$\max(s - K, 0)$ as $t$ increases to $T$. In particular the limit is $0$ when $s = K$.

The proof uses neither $T > 0$, which makes the range $0 \le t < T$ nonempty, nor $r > 0$, which is
a hypothesis of the source.

Source: N. Privault, *Notes on Stochastic Finance*, version of 2 May 2026 (Chapter 6, Exercise
6.4 a) ii), p. 265, the terminal condition at $t = T$ of the call formula). -/
public theorem tendsto_blackScholesCall_maturity {s K r σ T : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    (_hT : 0 < T) (_hr : 0 < r) (hs : 0 < s) :
    Tendsto (fun t => blackScholesCall s K r σ (T - t)) (𝓝[<] T) (𝓝 (max (s - K) 0)) := by
  refine (tendsto_blackScholesCall_nhdsGT_zero hs hK hσ).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h : Continuous fun t : ℝ => T - t := by fun_prop
    simpa using (h.tendsto T).mono_left nhdsWithin_le_nhds
  · exact eventually_of_mem self_mem_nhdsWithin fun t ht => sub_pos.2 ht

end MathlibExt.Probability.Finance.BlackScholesMaturityLimit
