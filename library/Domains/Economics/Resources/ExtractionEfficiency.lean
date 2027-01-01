/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.Consumer.Elasticity
public import Domains.Economics.Resources.ResourceTaxes
public import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Extraction efficiency with a greenhouse stock effect

The efficiency and Ramsey conditions are definitions along a path. `Extraction.Path.rules`
compares them with and without a stock effect and identifies their competitive counterparts.
It does not assert that they characterize a welfare optimum.

## References

- [H.-W. Sinn, *Public policies against global warming: a supply side approach*
  (International Tax and Public Finance 15(4), 2008, pp. 360–394, §3.1, (2)–(6),
  printed pp. 367–369; §3.4, (8)–(9), printed p. 372)][sinn2008public] (not read; unverified).
-/

@[expose] public noncomputable section

open Set Filter Domains.Economics.Resources
open scoped Topology

namespace Extraction

/-- A real-valued path or a scalar function of one input. -/
abbrev Curve := ℝ → ℝ

/-- Output as a function of capital, extraction, carbon in situ and calendar time, in that order. -/
abbrev Production := ℝ → ℝ → ℝ → ℝ → ℝ

/-- Data of an extraction path. `Path.feasible` gives the common restrictions and `Path.effect`
adds the marginal benefit of keeping carbon out of the atmosphere.

Source: [H.-W. Sinn, *Public policies against global warming: a supply side approach*
(§3.1, (2)–(6), printed pp. 367–369; §3.4, (8)–(9), printed p. 372)][sinn2008public]
(not read; unverified). -/
structure Path where
  /-- Output net of energy saving, non-fossil generation and global warming damage. -/
  f : Production
  /-- Man-made capital. -/
  K : Curve
  /-- Carbon stock in situ. -/
  S : Curve
  /-- Extraction flow. -/
  R : Curve
  /-- Aggregate consumption. -/
  C : Curve
  /-- Population. -/
  N : Curve
  /-- Extraction cost per unit as a function of the stock. -/
  g : Curve
  /-- Utility of per capita consumption. -/
  utility : Curve
  /-- Utility discount rate. -/
  ρ : ℝ
  /-- Market interest rate. -/
  interest : Curve

namespace Path

variable (a : Path)

/-- Per capita consumption `c = C / N`, used at positive population. -/
def consume (t : ℝ) : ℝ := a.C t / a.N t

/-- Absolute elasticity of marginal utility `|c U″(c) / U′(c)|`, using
`MathlibExt.Economics.Consumer.pointElasticity` at `c`. -/
def eta (t : ℝ) : ℝ :=
  |MathlibExt.Economics.Consumer.pointElasticity (deriv a.utility) (a.consume t)|

/-- Utilitarian welfare, the integral of `N(t) U(c(t)) exp(−ρt)` over positive time.
The economic interpretation requires positive population and an integrable discounted utility
stream. The Lebesgue integral is zero by convention for a nonintegrable integrand. -/
def welfare : ℝ := ∫ t in Ioi (0 : ℝ), a.N t * a.utility (a.consume t) * Real.exp (-a.ρ * t)

/-- Proportional consumption growth `ċ / c`, given by `logDeriv` at positive consumption. -/
def growth (t : ℝ) : ℝ := logDeriv a.consume t

/-- Marginal product `f_K` at the current inputs. -/
def capital (t : ℝ) : ℝ := deriv (fun k => a.f k (a.R t) (a.S t) t) (a.K t)

/-- Marginal product `f_R` along the path. Its time derivative includes changes in all inputs. -/
def resource (t : ℝ) : ℝ := deriv (fun r => a.f (a.K t) r (a.S t) t) (a.R t)

/-- Marginal product `f_S` of carbon left in situ. -/
def stock (t : ℝ) : ℝ := deriv (fun s => a.f (a.K t) (a.R t) s t) (a.S t)

/-- Net marginal product of extraction `f_R − g(S)`. -/
def net (t : ℝ) : ℝ := a.resource t - a.g (a.S t)

/-- Domain of the Ramsey expressions: population and per capita consumption are positive,
consumption is differentiable, and marginal utility is nonzero and differentiable at `c`. -/
def ramseyDomain (t : ℝ) : Prop :=
  0 < a.N t ∧ 0 < a.consume t ∧ DifferentiableAt ℝ a.consume t ∧
    deriv a.utility (a.consume t) ≠ 0 ∧ DifferentiableAt ℝ (deriv a.utility) (a.consume t)

/-- Common conditions on `I`: depletion `Ṡ = −R`, differentiable capital, extraction and
resource marginal, the domain of the Ramsey expressions, and output equal to consumption,
investment and extraction costs combined. Capital and extraction have positive marginal
products and negative own second partials. The unit cost decreases with stock. -/
def feasible (I : Set ℝ) : Prop := ∀ t ∈ I,
  HasDerivAt a.S (-a.R t) t ∧ DifferentiableAt ℝ a.K t ∧ DifferentiableAt ℝ a.R t ∧
  DifferentiableAt ℝ a.resource t ∧ a.ramseyDomain t ∧
  a.f (a.K t) (a.R t) (a.S t) t = a.C t + deriv a.K t + a.g (a.S t) * a.R t ∧
  0 < a.capital t ∧ 0 < a.resource t ∧ deriv a.g (a.S t) < 0 ∧
  deriv (deriv (fun k => a.f k (a.R t) (a.S t) t)) (a.K t) < 0 ∧
  deriv (deriv (fun r => a.f (a.K t) r (a.S t) t)) (a.R t) < 0

/-- Greenhouse stock effect: `f_S > 0` and `f_SS < 0` along the path on `I`.
These signs are not imposed when production is independent of the stock. -/
def effect (I : Set ℝ) : Prop := ∀ t ∈ I, 0 < a.stock t ∧
  deriv (deriv (fun s => a.f (a.K t) (a.R t) s t)) (a.S t) < 0

/-- Efficiency condition with a greenhouse effect, `f_K = (ḟ_R + f_S) / (f_R − g(S))`,
where the numerator uses the time derivative of `f_R` along the path and the denominator
must be nonzero. The same expression can be evaluated without a stock effect.

Source: [H.-W. Sinn, *Public policies against global warming: a supply side approach*
(§3.1, (2)–(6), printed pp. 367–369; §3.4, (8)–(9), printed p. 372)][sinn2008public]
(not read; unverified). -/
def green (t : ℝ) : Prop := a.net t ≠ 0 ∧
  a.capital t = (deriv a.resource t + a.stock t) / a.net t

/-- Modified Solow–Stiglitz condition `f_K = ḟ_R / (f_R − g(S))` with nonzero net product. -/
def solow (t : ℝ) : Prop := a.net t ≠ 0 ∧ a.capital t = deriv a.resource t / a.net t

/-- Normative Ramsey rule `f_K = ρ + η ĉ` on the domain of the growth and elasticity ratios. -/
def normative (t : ℝ) : Prop :=
  a.ramseyDomain t ∧ a.capital t = a.ρ + a.eta t * a.growth t

/-- Household Ramsey rule `i = ρ + η ĉ` on the same domain, with market interest `i`. -/
def household (t : ℝ) : Prop :=
  a.ramseyDomain t ∧ a.interest t = a.ρ + a.eta t * a.growth t

/-- Market condition `i = Ṗ / (P − g(S))` at a differentiable price with nonzero margin. -/
def market (P : Curve) (t : ℝ) : Prop := DifferentiableAt ℝ P t ∧ P t - a.g (a.S t) ≠ 0 ∧
  a.interest t = deriv P t / (P t - a.g (a.S t))

/-- **Comparison of the extraction and Ramsey conditions.** On a feasible path on an open
set of times `I`, the greenhouse equation reduces to the modified Solow–Stiglitz equation
if production is independent of stock. With the strict stock effect they cannot both hold.
At competitive prices `f_K = i` and `f_R = P` throughout `I`, the modified equation is
equivalent to the market condition and the normative Ramsey rule to the household rule.

Derived here from `Domains.Economics.Resources.ResourceTaxModel.hotelling_arbitrage`:
the market condition also holds for a stationary owner with the same cost, extraction,
stock and interest, sales factor one, zero cash flow tax growth and zero expropriation
hazard, provided the price is differentiable and the price-cost margin is nonzero on `I`.

Source: [H.-W. Sinn, *Public policies against global warming: a supply side approach*
(published version, §3.1, (2)–(6), printed pp. 367–369, and (1), printed p. 368;
§3.4, (8)–(9), printed p. 372)][sinn2008public] (not read; unverified). -/
theorem rules (I : Set ℝ) (ho : IsOpen I) (ha : a.feasible I) :
    ((∀ k r s s' t, a.f k r s t = a.f k r s' t) → ∀ t ∈ I, a.green t ↔ a.solow t) ∧
    (a.effect I → ∀ t ∈ I, a.green t → ¬a.solow t) ∧
    (∀ P, (∀ t ∈ I, a.capital t = a.interest t ∧ a.resource t = P t) →
      ∀ t ∈ I, (a.solow t ↔ a.market P t) ∧ (a.normative t ↔ a.household t)) ∧
    ∀ (M : ResourceTaxModel) (lam : Curve), M.g = a.g → M.θ = 1 → M.π = 0 → M.θhatStar = 0 →
      (∀ t ∈ I, a.interest t = M.i) → M.IsStationaryOn a.R a.S lam I →
      (∀ t ∈ I, DifferentiableAt ℝ M.P t) → (∀ t ∈ I, M.P t - a.g (a.S t) ≠ 0) →
      ∀ t ∈ I, a.market M.P t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ind t _
    have e : a.stock t = 0 := by
      have h : (fun s => a.f (a.K t) (a.R t) s t) = fun _ => a.f (a.K t) (a.R t) 0 t :=
        funext fun _ => ind _ _ _ _ _
      rw [stock, h, deriv_const]
    simp [green, solow, e]
  · rintro he t ht ⟨hn, h⟩ ⟨_, hs⟩
    have eq := (div_left_inj₀ hn).mp (h.symm.trans hs)
    exact (he t ht).1.ne' (add_left_cancel (eq.trans (add_zero _).symm))
  · intro P hc t ht
    have e : a.resource =ᶠ[𝓝 t] P := by
      filter_upwards [ho.mem_nhds ht] with y hy using (hc y hy).2
    have hP := (e.differentiableAt_iff (𝕜 := ℝ)).mp (ha t ht).2.2.2.1
    simp [solow, market, net, normative, household, (hc t ht).1, (hc t ht).2, e.deriv_eq, hP]
  · intro M lam hg hθ hπ hstar hi hs hp hn t ht
    have hot := M.hotelling_arbitrage ho hs hp (fun y hy => (ha y hy).1)
      (by simpa [hθ, hg] using hn)
    exact ⟨hp t ht, hn t ht, by simpa [hg, hπ, hi t ht] using hot.2.2.2.1 hθ hstar t ht⟩

end Path
end Extraction
