/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.GranularEconomy
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Basic

/-!
# Aggregation in a granular economy with comovement

Gabaix's aggregation of a granular economy: at the planner's optimum GDP is
`Y = Λ L^α K^{1-α}`, the sales sum to `Y / b` and each sales share is a power of the firm's
productivity; in the short run, with capital and each firm's quasi-fixed labor input fixed, small
productivity shocks give the stated aggregate responses; firm sales also have a direct
firm-specific term.

* `plannerOptimum_aggregation`: part 1, (20)–(23).
* `shortRun_firstOrderResponses`: part 2, Proposition 4 (24)–(28) with (33).

## References

* [X. Gabaix, *The granular origins of aggregate fluctuations* (§3, pp. 13–15, and
  Appendix B, pp. 32–34)][gabaix2009granular]
-/

@[expose] public section

namespace WantedExt.Economics.GranularComovementWanted

open Domains.Economics.GranularEconomy Filter Topology

variable {N : ℕ}

/-- **Aggregation at the planner's optimum.** Let `α, b ∈ (0, 1)`, `ψ > 1`, `ξ ∈ (0, 1)`,
productivities `A_i > 0` and capital `K > 0`, and let `(K_i, L_i, X_i)` be a planner's optimum,
with outputs `Q_i` and GDP `Y`. With `Λ = (∑_i A_i^{1/(ψ-1)})^{(ψ-1)/b}`, aggregate labor
`L = ∑_i L_i` and prices `p_i = ∂H/∂Q_i` in units of the aggregate good:
`Y = Λ L^α K^{1-α}`, `∑_i p_i Q_i = Y / b`, and `p_i Q_i / Y = (1/b) (A_i / Λ^b)^{1/(ψ-1)}` for
every `i`.

The source assumes prices equal marginal costs and states these at the optimum; `K > 0` is a
hypothesis here.

Source: [X. Gabaix, *The granular origins of aggregate fluctuations* (§3, (18)–(23), pp. 13–14,
and Appendix B, Proof of Proposition 4, Step 1, p. 32)][gabaix2009granular]. -/
public theorem_wanted plannerOptimum_aggregation {α b ψ ξ K : ℝ}
    (hα : 0 < α ∧ α < 1) (hb : 0 < b ∧ b < 1) (hψ : 1 < ψ) (hξ : 0 < ξ ∧ ξ < 1)
    (A : Fin N → ℝ) (hA : ∀ i, 0 < A i) (hK : 0 < K) {k l x : Fin N → ℝ}
    (hopt : IsPlannerOptimum α b ψ ξ A K k l x) :
    let Q := fun i => firmOutput α b (A i) (l i) (k i) (x i)
    gdp ψ Q x = tfp ψ b A * (∑ i, l i) ^ α * K ^ (1 - α) ∧
      ∑ i, price ψ Q i * Q i = gdp ψ Q x / b ∧
      ∀ i, price ψ Q i * Q i / gdp ψ Q x =
        (1 / b) * (A i / tfp ψ b A ^ b) ^ (1 / (ψ - 1))

/-- **First-order responses in the short run.** With the parameters of
`plannerOptimum_aggregation` and `λ ∈ (0, 1]`, start from a planner's optimum `(K_i, L_i, X_i)`
at productivities `A_i(0)`. Split its labor as `L_i = L_{V,i}(0)^λ L_{F,i}^{1-λ}`, with
`L_{F,i} > 0` and `L_{V,i}(0) = c L_{F,i}` for one `c > 0`. Let the productivities `A_i(t)` move
with `Â_i = A_i'(0) / A_i(0)`, and let `(L_{V,i}(t), X_i(t))` be short-run optima at `A(t)`, with
`K_i` and `L_{F,i}` fixed, for `t` near `0`, differentiable at `0` and equal at `0` to the
initial allocation. Write `Ẑ = (log Z)'(0)` for a quantity `Z(t)`, with `Y(t)` GDP,
`S_i(t) = p_i(t) Q_i(t)` firm `i`'s sales, `L(t) = L_V(t)^λ L_F^{1-λ}` aggregate labor and
`w(t) = (1/ξ) L(t)^{1/ξ - 1}` the wage, the marginal disutility of labor. Then
`Λ̂ = ∑_i (S_i(0) / Y(0)) Â_i` for `Λ = (∑_i A_i^{1/(ψ-1)})^{(ψ-1)/b}`, `Ŷ = Λ̂ / (1 - αξ)`,
`L̂ = ξ Ŷ`, `ŵ = (1 - ξ) Ŷ`, and `Ŝ_i = β Â_i + (1 - β b (1 - αξ)) Ŷ` for every `i`, with
`β = 1 / (ψ - bαλ - 1 + b)`.

The source log-differentiates the planner's first-order conditions; the short-run optima are
assumed differentiable here. The source does not say how each firm's labor splits into
`L_{V,i}` and `L_{F,i}`; the common ratio `c` is the reading here, so that
`L_V(0)^λ L_F^{1-λ} = ∑_i L_i` at the start. Its log wage change for `λ < 1` is
`λ ŵ_V + (1 - λ) ŵ_F`, a weighted average of the log changes in the marginal products of
variable and quasi-fixed labor. Here the wage level is the marginal disutility of aggregate
labor, as in the source's case `λ = 1`. The source's equations (29)–(32) for
production, price, employment and sales per employee are not stated here.

Source: [X. Gabaix, *The granular origins of aggregate fluctuations* (§3, p. 14, Proposition 4,
(24)–(28) and (33), p. 15, and Appendix B, Proof of Proposition 4, pp. 32–34)][gabaix2009granular].
-/
public theorem_wanted shortRun_firstOrderResponses {α b ψ ξ lam K : ℝ}
    (hα : 0 < α ∧ α < 1) (hb : 0 < b ∧ b < 1) (hψ : 1 < ψ) (hξ : 0 < ξ ∧ ξ < 1)
    (hlam : 0 < lam ∧ lam ≤ 1) (hK : 0 < K)
    (A : ℝ → Fin N → ℝ) (Ahat : Fin N → ℝ) (hA0 : ∀ i, 0 < A 0 i)
    (hA : ∀ i, HasDerivAt (fun t => A t i) (Ahat i * A 0 i) 0)
    {k l x : Fin N → ℝ} (hopt : IsPlannerOptimum α b ψ ξ (A 0) K k l x)
    (lF : Fin N → ℝ) (lV xs : ℝ → Fin N → ℝ) (hlF : ∀ i, 0 < lF i)
    (hsplit : ∃ c, 0 < c ∧ ∀ i, lV 0 i = c * lF i)
    (hl : ∀ i, l i = lV 0 i ^ lam * lF i ^ (1 - lam)) (hx : xs 0 = x)
    (hsr : ∀ᶠ t in 𝓝 0, IsShortRunOptimum α b ψ ξ lam (A t) k lF (lV t) (xs t))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun t => lV t i) 0 ∧
      DifferentiableAt ℝ (fun t => xs t i) 0) :
    let Q := fun t i => firmOutput α b (A t i) (lV t i ^ lam * lF i ^ (1 - lam)) (k i) (xs t i)
    let Y := fun t => gdp ψ (Q t) (xs t)
    let S := fun t i => price ψ (Q t) i * Q t i
    let L := fun t => (∑ i, lV t i) ^ lam * (∑ i, lF i) ^ (1 - lam)
    let w := fun t => (1 / ξ) * L t ^ (1 / ξ - 1)
    let Λhat := ∑ i, S 0 i / Y 0 * Ahat i
    let Yhat := Λhat / (1 - α * ξ)
    let β := 1 / (ψ - b * α * lam - 1 + b)
    HasDerivAt (fun t => Real.log (tfp ψ b (A t))) Λhat 0 ∧
      HasDerivAt (fun t => Real.log (Y t)) Yhat 0 ∧
      HasDerivAt (fun t => Real.log (L t)) (ξ * Yhat) 0 ∧
      HasDerivAt (fun t => Real.log (w t)) ((1 - ξ) * Yhat) 0 ∧
      ∀ i, HasDerivAt (fun t => Real.log (S t i))
        (β * Ahat i + (1 - β * b * (1 - α * ξ)) * Yhat) 0

end WantedExt.Economics.GranularComovementWanted
