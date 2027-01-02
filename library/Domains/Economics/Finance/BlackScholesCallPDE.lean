/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Finance.BlackScholesGreeks
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Probability.Statistics.WeightedGaussianObservation

/-!
# The Black–Scholes equation for a European call

`Premium.C` evaluates the call at time to maturity $T-t$. The partial derivatives in
`Premium.pde` differentiate the one-variable sections, holding the other coordinate fixed.
In particular, increasing calendar time $t$ decreases the time to maturity.
-/

@[expose] public section

open ProbabilityTheory Real Set Filter Topology
open MathlibExt.Probability.Finance.BlackScholes MathlibExt.Probability.Finance.BlackScholesGreeks

namespace Premium

/-- The European call price at calendar time $t$ and spot $s$, given by `blackScholesCall`
with strike $K$, interest rate $r$, volatility $\sigma$ and remaining time $T-t$. Its usual
domain is $s,K,\sigma>0$ and $t<T$. Outside it the formula uses $x/0=0$, $\sqrt x=0$ for
$x\le 0$, $\log 0=0$ and $\log x=\log|x|$ for $x<0$; it does not prescribe a payoff at $T$. -/
noncomputable def C (K r σ T t s : ℝ) : ℝ := blackScholesCall s K r σ (T - t)

/-- The call delta `blackScholesDelta` at remaining time $T-t$, with the conventions of `C`.
This is the spot derivative for $s,K,\sigma>0$ and $t<T$. -/
noncomputable def delta (K r σ T t s : ℝ) : ℝ := blackScholesDelta s K r σ (T - t)

/-- The call gamma $\varphi(d_1)/(s\sigma\sqrt{T-t})$, where $\varphi$ is the standard normal
density and `d1` uses remaining time $T-t$. This is the second spot derivative for
$s,K,\sigma>0$ and $t<T$. The conventions of `C` apply, including division by zero giving zero. -/
noncomputable def gamma (K r σ T t s : ℝ) : ℝ :=
  gaussianPDFReal 0 1 (d1 s K r σ (T - t)) / (s * (σ * √(T - t)))

/-- The expression $rC-rs\,\mathrm{delta}-\sigma^2s^2\,\mathrm{gamma}/2$, with the conventions
of `C`. This is the calendar-time derivative for $s,K,\sigma>0$ and $t<T$. -/
noncomputable def theta (K r σ T t s : ℝ) : ℝ :=
  r * C K r σ T t s - r * s * delta K r σ T t s - σ ^ 2 / 2 * s ^ 2 * gamma K r σ T t s

/-- For positive strike, volatility and spot, any real rate and $t<T$, the call price has
calendar-time derivative `theta`. This holds on the open extension to negative times.

Source: derived here using `ProbabilityTheory.hasDerivAt_stdNormal_cdf` and
`MathlibExt.Probability.Finance.BlackScholesGreeks.blackScholes_phi_identity`. -/
theorem time {K σ T t s : ℝ} (r : ℝ) (hk : 0 < K) (hv : 0 < σ) (ht : t < T) (hs : 0 < s) :
    HasDerivAt (fun u ↦ C K r σ T u s) (theta K r σ T t s) t := by
  have hτ := sub_pos.mpr ht
  have hroot := Real.sqrt_pos.mpr hτ
  have h := (hasDerivAt_id' t).const_sub T
  have hd : DifferentiableAt ℝ (fun u ↦ d1 s K r σ (T - u)) t :=
    (((h.const_mul (r + σ ^ 2 / 2)).const_add (log (s / K))).div
      ((h.sqrt hτ.ne').const_mul σ) (mul_pos hv hroot).ne').differentiableAt
  -- The two normal arguments share a derivative term that cancels by the density identity.
  let b := deriv (fun u ↦ d1 s K r σ (T - u)) t
  have h₁ : HasDerivAt (fun u ↦ d1 s K r σ (T - u)) b t := hd.hasDerivAt
  have h₂ : HasDerivAt (fun u ↦ d2 s K r σ (T - u)) (b - σ * (-1 / (2 * √(T - t)))) t :=
    h₁.sub ((h.sqrt hτ.ne').const_mul σ)
  have c₁ := (hasDerivAt_stdNormal_cdf _).comp t h₁
  have c₂ := (hasDerivAt_stdNormal_cdf _).comp t h₂
  have discount := ((h.const_mul r).neg.exp).const_mul K
  apply ((c₁.const_mul s).sub (discount.mul c₂)).congr_deriv
  have hφ := blackScholes_phi_identity (r := r) hs hk hv hτ
  simp only [Function.comp_apply, Pi.neg_apply, theta, C, blackScholesCall, delta,
    blackScholesDelta, gamma]
  field_simp
  rw [mul_comm r (T - t)] at hφ
  linear_combination (2 * b * √(T - t) + σ) * hφ

/-- For positive strike, volatility and spot, any real rate and $t<T$, the first two spot
derivatives of the call price are `delta` and `gamma`.

Source: derived here using
`MathlibExt.Probability.Finance.BlackScholesGreeks.hasDerivAt_blackScholesCall_S0` and
`ProbabilityTheory.hasDerivAt_stdNormal_cdf`. -/
theorem spot {K σ T t s : ℝ} (r : ℝ) (hk : 0 < K) (hv : 0 < σ) (ht : t < T) (hs : 0 < s) :
    HasDerivAt (C K r σ T t) (delta K r σ T t s) s ∧
      HasDerivAt (deriv (C K r σ T t)) (gamma K r σ T t s) s := by
  have first (x : ℝ) (hx : 0 < x) : HasDerivAt (C K r σ T t) (delta K r σ T t x) x :=
    hasDerivAt_blackScholesCall_S0 hx hk hv (sub_pos.mpr ht)
  have eq : deriv (C K r σ T t) =ᶠ[𝓝 s] delta K r σ T t := by
    filter_upwards [lt_mem_nhds hs] with x hx
    exact (first x hx).deriv
  have hd : HasDerivAt (fun x ↦ d1 x K r σ (T - t)) (1 / (s * (σ * √(T - t)))) s := by
    have hlog := ((hasDerivAt_id' s).div_const K).log (div_pos hs hk).ne'
    apply ((hlog.add_const ((r + σ ^ 2 / 2) * (T - t))).div_const (σ * √(T - t))).congr_deriv
    field_simp
  refine ⟨first s hs, HasDerivAt.congr_of_eventuallyEq ?_ eq⟩
  apply ((hasDerivAt_stdNormal_cdf _).comp s hd).congr_deriv
  simp [gamma, div_eq_mul_inv]

/-- **The Black–Scholes equation for a European call.** Let the strike $K$, interest rate $r$,
volatility $\sigma$ and maturity $T$ be positive. For calendar time $0\le t<T$ and spot $s>0$,
write $\tau=T-t$, $d_1=(\log(s/K)+(r+\sigma^2/2)\tau)/(\sigma\sqrt{\tau})$ and
$d_2=d_1-\sigma\sqrt{\tau}$. With $\Phi$ the standard normal distribution function, the call
price $C(t,s)=s\Phi(d_1)-Ke^{-r\tau}\Phi(d_2)$ satisfies

$$
\partial_t C + rs\,\partial_s C + \tfrac12\sigma^2s^2\,\partial_s^2 C = rC.
$$

The price and these three partial derivatives are jointly continuous on this domain. The
derivatives are `theta`, `delta` and `gamma`, respectively. At $t=0$ the time derivative is
from the right and agrees with the derivative of the formula extended to $t<T$. There is no
claim at maturity. The signs of $r$ and $T$ retain the stated model: the calculation needs
only $T-t>0$ for the time variables and works for any real rate.

The derivative formulas are derived here in `Premium.time` and `Premium.spot`. Continuity uses
`ProbabilityTheory.continuous_cdf_gaussianReal` and
`ProbabilityTheory.hasDerivAt_gaussianPDFReal_argument`.

Source: N. Privault, *Notes on Stochastic Finance*, version of 2 May 2026,
[Chapter 6](https://personal.ntu.edu.sg/nprivault/MA5182/black-scholes-pde.pdf), call problem
(6.11) and Proposition 6.3, pp. 237–238, formulas (6.12)–(6.14) before maturity, proof in
Proposition 6.11, pp. 261–262, and delta (6.17), Proposition 6.4, p. 240; positive rate in
[Section 5.4](https://personal.ntu.edu.sg/nprivault/MA5182/continuous-time-model.pdf), (5.16),
p. 213 (not read; unverified).

Source: N. Privault, *Introduction to Stochastic Finance with Market Examples*, 2nd edition,
Chapman & Hall/CRC, 2022, the published edition of the notes (not read; unverified).

Source: F. Black and M. Scholes, *The pricing of options and corporate liabilities*,
Journal of Political Economy 81(3), 1973, pp. 637–654, for the equation and its call solution
(not read; unverified).

Source: S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*, Springer,
2004, Section 4.5, for the Black–Scholes–Merton equation (not read; unverified). -/
theorem pde (K r σ T : ℝ) (hk : 0 < K) (_hr : 0 < r) (hv : 0 < σ) (_hT : 0 < T) :
    let D := Ico 0 T ×ˢ Ioi (0 : ℝ)
    ContinuousOn (fun z ↦ C K r σ T z.1 z.2) D ∧
    ContinuousOn (fun z ↦ delta K r σ T z.1 z.2) D ∧
    ContinuousOn (fun z ↦ gamma K r σ T z.1 z.2) D ∧
    ContinuousOn (fun z ↦ theta K r σ T z.1 z.2) D ∧
    ∀ t ∈ Ico 0 T, ∀ s > 0,
      HasDerivWithinAt (fun u ↦ C K r σ T u s) (theta K r σ T t s) (Ici 0) t ∧
      HasDerivAt (C K r σ T t) (delta K r σ T t s) s ∧
      HasDerivAt (deriv (C K r σ T t)) (gamma K r σ T t s) s ∧
      deriv (fun u ↦ C K r σ T u s) t + r * s * deriv (C K r σ T t) s +
        σ ^ 2 / 2 * s ^ 2 * deriv (deriv (C K r σ T t)) s = r * C K r σ T t s := by
  intro D
  have hτ : ContinuousOn (fun z : ℝ × ℝ ↦ T - z.1) D := continuousOn_const.sub continuousOn_fst
  have hσ : ContinuousOn (fun z : ℝ × ℝ ↦ σ * √(T - z.1)) D := continuousOn_const.mul hτ.sqrt
  have pos (z : ℝ × ℝ) (hz : z ∈ D) : 0 < σ * √(T - z.1) :=
    mul_pos hv (Real.sqrt_pos.mpr (sub_pos.mpr hz.1.2))
  have h₁ : ContinuousOn (fun z : ℝ × ℝ ↦ d1 z.2 K r σ (T - z.1)) D := by
    have hlog : ContinuousOn (fun z : ℝ × ℝ ↦ log (z.2 / K)) D :=
      (continuousOn_snd.div_const K).log (fun _ hz ↦ (div_pos hz.2 hk).ne')
    exact (hlog.add (continuousOn_const.mul hτ)).div hσ (fun z hz ↦ (pos z hz).ne')
  have h₂ : ContinuousOn (fun z : ℝ × ℝ ↦ d2 z.2 K r σ (T - z.1)) D := h₁.sub hσ
  have hΦ := continuous_cdf_gaussianReal 0 (v := 1) one_ne_zero
  have hd : ContinuousOn (fun z ↦ delta K r σ T z.1 z.2) D := hΦ.comp_continuousOn h₁
  have hC : ContinuousOn (fun z ↦ C K r σ T z.1 z.2) D := by
    have disc : ContinuousOn (fun z : ℝ × ℝ ↦ K * exp (-(r * (T - z.1)))) D := by fun_prop
    exact (continuousOn_snd.mul hd).sub (disc.mul (hΦ.comp_continuousOn h₂))
  have hφ : Continuous (gaussianPDFReal 0 1) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_gaussianPDFReal_argument 0 1 x).continuousAt
  have hg : ContinuousOn (fun z ↦ gamma K r σ T z.1 z.2) D :=
    (hφ.comp_continuousOn h₁).div (continuousOn_snd.mul hσ)
      (fun z hz ↦ (mul_pos hz.2 (pos z hz)).ne')
  refine ⟨hC, hd, hg, ?_, ?_⟩
  · unfold theta
    fun_prop
  · intro t ht s hs
    obtain ⟨d, g⟩ := spot r hk hv ht.2 hs
    have v := time r hk hv ht.2 hs
    refine ⟨v.hasDerivWithinAt, d, g, ?_⟩
    rw [v.deriv, d.deriv, g.deriv, theta]
    ring

end Premium
