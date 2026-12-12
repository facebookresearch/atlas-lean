/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WantedExt.Biology.IntegratedCompartmentalModelsWanted

/-!
# Separable static heterogeneity by redefining the depletion function

Hosts carry a static trait in a measurable space `Ω` with trait distribution `Φ`, and
`s(t, x)` is the probability that a host with trait `x` is still susceptible at time `t`. The
heterogeneous Kermack–McKendrick model is `∂ₜ s(t, x) = -F(t, x) s(t, x)` with
`F(t, x) = N ∫₀^∞ ∫_Ω A(τ, x, ξ) F(t - τ, ξ) s(t - τ, ξ) Φ(dξ) dτ`.

Under separable mixing `A(τ, x, ξ) = a(x) b(τ) c(ξ)` the infinite-dimensional state collapses
to a scalar cumulative force of infection obeying a renewal equation with the trait-averaged
depletion function `Ψ`, and, when `b(τ) = U e^{τΣ} V`, to the integrated compartmental system
of `WantedExt.Biology.IntegratedCompartmentalModelsWanted` with `Ψ` in place of the
homogeneous response: separable heterogeneity costs no extra dimension. Section 6 rewrites
the heterogeneous system in standard form, driven by the susceptible fraction of a reference
trait.

Source: O. Diekmann and H. Inaba, "A systematic procedure for incorporating separable static
heterogeneity into compartmental epidemic models", Journal of Mathematical Biology (2023),
Sections 5 and 6, Equations (5.1)–(5.7) and (6.1)–(6.10),
https://doi.org/10.1007/s00285-023-01865-0.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SeparableStaticHeterogeneityWanted

open MeasureTheory Filter Set
open scoped Topology
open WantedExt.Biology.IntegratedCompartmentalModelsWanted

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The trait-averaged depletion function
$\Psi(w) = N \int_\Omega c(\xi)\bigl(1 - e^{-a(\xi) w}\bigr)\,\Phi(d\xi)$ of a population of
size $N$ with trait distribution $\Phi$, relative susceptibility $a$ and relative
infectiousness $c$: the $c$-weighted average over traits of the homogeneous response
`response N` at the trait-specific cumulative force of infection $a(\xi) w$. The integral is
taken to be $0$ when the integrand is not integrable.

Source: O. Diekmann and H. Inaba, "A systematic procedure for incorporating separable static
heterogeneity into compartmental epidemic models", Journal of Mathematical Biology (2023),
Section 5, Equation (5.6), https://doi.org/10.1007/s00285-023-01865-0. -/
noncomputable def depletion (N : ℝ) (Φ : Measure Ω) (a c : Ω → ℝ) (w : ℝ) : ℝ :=
  ∫ ξ, c ξ * response N (a ξ * w) ∂Φ

/-- The function $\Psi'(w) = N \int_\Omega c(\xi) a(\xi) e^{-a(\xi) w}\,\Phi(d\xi)$, the
explicit formula the source gives for the derivative of the trait-averaged depletion function
`depletion`. This definition is that formula; that it is the derivative of `depletion` is a
conclusion of `separable_static_heterogeneity`, under the hypotheses stated there. The
integral is taken to be $0$ when the integrand is not integrable.

Source: O. Diekmann and H. Inaba, "A systematic procedure for incorporating separable static
heterogeneity into compartmental epidemic models", Journal of Mathematical Biology (2023),
Section 6, Equation (6.7), https://doi.org/10.1007/s00285-023-01865-0. -/
noncomputable def depletionDeriv (N : ℝ) (Φ : Measure Ω) (a c : Ω → ℝ) (w : ℝ) : ℝ :=
  N * ∫ ξ, c ξ * a ξ * Real.exp (-(a ξ * w)) ∂Φ

/-- **Separable static heterogeneity by redefining the depletion function** (Diekmann and
Inaba). Hosts carry a static trait in a measurable space `Ω` with trait distribution `Φ`, a
probability measure, in a population of size `N > 0`. Here `s t x` is the probability that a
host of trait `x` is still susceptible at time `t`, with `s(-∞, x) = 1`, and `F t x` is the
force of infection on trait `x`. The model is `∂ₜ s(t, x) = -F(t, x) s(t, x)` together with
`F(t, x) = N ∫₀^∞ ∫_Ω A(τ, x, ξ) F(t - τ, ξ) s(t - τ, ξ) Φ(dξ) dτ`, and mixing is separable:
`A(τ, x, ξ) = a(x) b(τ) c(ξ)`, with relative susceptibility `a` and relative infectiousness
`c`. Write `Ψ = depletion N Φ a c` and `Ψ' = depletionDeriv N Φ a c`.

1. There is a scalar `w` with `∫_{-∞}^t F(σ, x) dσ = a(x) w(t)` and
   `s(t, x) = exp (-a(x) w(t))` for all `t` and `x`, and
   `w(t) = ∫₀^∞ b(τ) Ψ(w(t - τ)) dτ`.
2. `Ψ` is differentiable with derivative `Ψ'`.
3. Let `b(τ) = U e^{τΣ} V` for `τ ≥ 0`, with the complex spectrum of `Σ` in the open left
   half-plane. A continuous `w` that tends to `0` in the infinite past and solves the renewal
   equation of item 1 has an absolutely integrable convolution state
   `Q(t) = ∫₀^∞ Ψ(w(t - τ)) e^{τΣ} V dτ`, and `Q' = Σ Q + Ψ(U Q) V` and `w = U Q`: the
   integrated compartmental system of `integrated_compartmental_models` holds unchanged
   except that `Ψ` replaces `response N`.
4. Normalize `a(x̄) = c(x̄) = 1` at a reference trait `x̄` and write `s̄ = s(·, x̄)`,
   `F̄ = F(·, x̄)` and `Y(t) = N ∫_Ω c(ξ) y(t, ξ) Φ(dξ)` for the infectiousness-weighted state
   `y(t, ξ) = ∫₀^∞ e^{τΣ} V F(t - τ, ξ) s(t - τ, ξ) dτ`. With `b` and `Σ` as in item 3, every
   `w` with `∫_{-∞}^t F(σ, x) dσ = a(x) w(t)` satisfies `w = -log s̄`; moreover
   `s(t, x) = s̄(t) ^ a(x)`, so the fraction of the population still susceptible is
   `∫_Ω s̄(t) ^ a(ξ) Φ(dξ)`; the integrals defining `Y` converge; and the standard form
   `s̄' = -F̄ s̄`, `Y' = Σ Y + (F̄ Ψ'(-log s̄)) V`, `F̄ = U Y` holds, whose first equation
   restates the model's first law at the reference trait.

Source: O. Diekmann and H. Inaba, "A systematic procedure for incorporating separable static
heterogeneity into compartmental epidemic models", Journal of Mathematical Biology (2023),
Section 5, Equations (5.1)–(5.7) (items 1 and 3), and Section 6, Equations (6.1)–(6.10)
(items 2 and 4), https://doi.org/10.1007/s00285-023-01865-0. Measurability of `a`, `c` and
`b`, joint measurability of `s` and `F` and continuity of `F` in time, nonnegativity of `a`,
`c`, `F` and of `b` on `[0, ∞)`, and boundedness of `a` and `c` are regularity assumptions
that make the integrals and the differentiations meaningful; the source leaves them implicit,
as it leaves the stability of `Σ`, the hypothesis under which
`integrated_compartmental_models` reads the convolution state. The source does not prove
item 2: it differentiates under the integral sign without comment. The conclusions hold for
every real `N`, since for `N ≤ 0` the law for `F` forces `F = 0`, so `N > 0`, the source's
population size, is kept only as `_hN`; likewise the source's normalization `c(x̄) = 1`, which
item 4 does not use, is kept only as `_hcbar`. The source's remarks that `Ψ` is the
homogeneous response when `a` and `c` are identically one, and that only the mean of `c`
matters when `a` is identically one, are not part of this statement. -/
theorem_wanted separable_static_heterogeneity
    (N : ℝ) (_hN : 0 < N) (Φ : Measure Ω) [IsProbabilityMeasure Φ]
    (a c : Ω → ℝ) (hameas : Measurable a) (hcmeas : Measurable c)
    (hanonneg : ∀ ξ, 0 ≤ a ξ) (hcnonneg : ∀ ξ, 0 ≤ c ξ)
    (habdd : ∃ C, ∀ ξ, a ξ ≤ C) (hcbdd : ∃ C, ∀ ξ, c ξ ≤ C)
    (b : ℝ → ℝ) (hbmeas : Measurable b) (hbnonneg : ∀ τ, 0 ≤ τ → 0 ≤ b τ)
    (A : ℝ → Ω → Ω → ℝ) (hA : ∀ τ x ξ, A τ x ξ = a x * b τ * c ξ)
    (s F : ℝ → Ω → ℝ)
    (hsmeas : Measurable (Function.uncurry s)) (hFmeas : Measurable (Function.uncurry F))
    (hFcont : ∀ x, Continuous fun t => F t x) (hFnonneg : ∀ t x, 0 ≤ F t x)
    (hspast : ∀ x, Tendsto (fun t => s t x) atBot (𝓝 1))
    (hsderiv : ∀ t x, HasDerivAt (fun r => s r x) (-(F t x * s t x)) t)
    (hforce : ∀ t x, F t x =
      N * ∫ τ in Ici (0 : ℝ), ∫ ξ, A τ x ξ * F (t - τ) ξ * s (t - τ) ξ ∂Φ) :
    (∃ w : ℝ → ℝ,
      (∀ t x, (∫ σ in Iic t, F σ x) = a x * w t) ∧
      (∀ t x, s t x = Real.exp (-(a x * w t))) ∧
      (∀ t, w t = ∫ τ in Ici (0 : ℝ), b τ * depletion N Φ a c (w (t - τ)))) ∧
    (∀ w : ℝ, HasDerivAt (depletion N Φ a c) (depletionDeriv N Φ a c w) w) ∧
    (∀ (n : ℕ) (U : (Fin n → ℝ) →L[ℝ] ℝ) (sigma : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
        (V : Fin n → ℝ),
      (∀ z ∈ spectrum ℂ
        ((LinearMap.toMatrix' sigma.toLinearMap).map Complex.ofReal), z.re < 0) →
      (∀ τ, 0 ≤ τ → b τ = infectionKernel U sigma V τ) →
      ∀ w : ℝ → ℝ, Continuous w → Tendsto w atBot (𝓝 0) →
        (∀ t, w t = ∫ τ in Ici (0 : ℝ), b τ * depletion N Φ a c (w (t - τ))) →
        let Q : ℝ → (Fin n → ℝ) := fun t => ∫ τ in Ici (0 : ℝ),
          depletion N Φ a c (w (t - τ)) • (NormedSpace.exp (τ • sigma)) V
        (∀ t, IntegrableOn (fun τ =>
            depletion N Φ a c (w (t - τ)) • (NormedSpace.exp (τ • sigma)) V)
          (Ici (0 : ℝ))) ∧
        (∀ t, HasDerivAt Q (sigma (Q t) + depletion N Φ a c (U (Q t)) • V) t) ∧
        (∀ t, w t = U (Q t))) ∧
    (∀ (n : ℕ) (U : (Fin n → ℝ) →L[ℝ] ℝ) (sigma : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
        (V : Fin n → ℝ) (xbar : Ω),
      (∀ z ∈ spectrum ℂ
        ((LinearMap.toMatrix' sigma.toLinearMap).map Complex.ofReal), z.re < 0) →
      (∀ τ, 0 ≤ τ → b τ = infectionKernel U sigma V τ) →
      a xbar = 1 → (_hcbar : c xbar = 1) →
      let sbar : ℝ → ℝ := fun t => s t xbar
      let Fbar : ℝ → ℝ := fun t => F t xbar
      let Y : ℝ → (Fin n → ℝ) := fun t =>
        N • ∫ ξ, c ξ • standardState sigma V (fun r => F r ξ) (fun r => s r ξ) t ∂Φ
      (∀ w : ℝ → ℝ, (∀ t x, (∫ σ in Iic t, F σ x) = a x * w t) →
        ∀ t, w t = -Real.log (sbar t)) ∧
      (∀ t x, s t x = sbar t ^ a x) ∧
      (∀ t, (∫ ξ, s t ξ ∂Φ) = ∫ ξ, sbar t ^ a ξ ∂Φ) ∧
      (∀ t ξ, IntegrableOn (fun τ =>
          (F (t - τ) ξ * s (t - τ) ξ) • (NormedSpace.exp (τ • sigma)) V) (Ici (0 : ℝ))) ∧
      (∀ t, Integrable
        (fun ξ => c ξ • standardState sigma V (fun r => F r ξ) (fun r => s r ξ) t) Φ) ∧
      (∀ t, HasDerivAt sbar (-(Fbar t * sbar t)) t) ∧
      (∀ t, HasDerivAt Y
        (sigma (Y t) + (Fbar t * depletionDeriv N Φ a c (-Real.log (sbar t))) • V) t) ∧
      (∀ t, Fbar t = U (Y t)))

end WantedExt.Biology.Epidemiology.SeparableStaticHeterogeneityWanted
