/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A granular economy with comovement

Gabaix's economy of `N` firms. Firm `i` produces `Q_i` from labor, capital and the aggregate
good, GDP is the CES aggregate of the `Q_i` net of the intermediate inputs, and a planner
maximizes GDP net of the disutility of labor. In the short run, capital and each firm's
quasi-fixed labor input (with exponent `1 - λ`) are fixed.

* `firmOutput`, `grossOutput`, `gdp`, `price` and `tfp`: the production side.
* `IsPlannerOptimum`: the planner's allocation.
* `IsShortRunOptimum`: the planner's allocation with capital and quasi-fixed labor held fixed.

## References

* [X. Gabaix, *The granular origins of aggregate fluctuations* (§3, pp. 13–15, and
  Appendix B, pp. 32–34)][gabaix2009granular]
-/

@[expose] public section

namespace Domains.Economics.GranularEconomy

variable {N : ℕ}

/-- **Firm output.** With labor `L`, capital `K` and intermediate input `X` of the aggregate
good, a firm of productivity `A` produces `Q = A (L^α K^{1-α})^b X^{1-b} / (b^b (1-b)^{1-b})`.

Source: [X. Gabaix, *The granular origins of aggregate fluctuations* (§3, (18),
p. 13)][gabaix2009granular]. -/
noncomputable def firmOutput (α b A L K X : ℝ) : ℝ :=
  A * (L ^ α * K ^ (1 - α)) ^ b * X ^ (1 - b) / (b ^ b * (1 - b) ^ (1 - b))

/-- **Gross output.** The CES aggregate `H = (∑_i Q_i^{1/ψ})^ψ` of the firms' outputs.

Source: [X. Gabaix, *The granular origins of aggregate fluctuations* (Appendix B, Proof of
Proposition 4, (53), p. 32)][gabaix2009granular]. -/
noncomputable def grossOutput (ψ : ℝ) (Q : Fin N → ℝ) : ℝ :=
  (∑ i, Q i ^ (1 / ψ)) ^ ψ

/-- **GDP.** Gross output net of the intermediate inputs, `Y = (∑_i Q_i^{1/ψ})^ψ - ∑_i X_i`.

Source: [X. Gabaix, *The granular origins of aggregate fluctuations* (§3, (19),
p. 13)][gabaix2009granular]. -/
noncomputable def gdp (ψ : ℝ) (Q X : Fin N → ℝ) : ℝ :=
  grossOutput ψ Q - ∑ i, X i

/-- **Prices.** The price `p_i = ∂H/∂Q_i = (∑_j Q_j^{1/ψ})^{ψ-1} Q_i^{1/ψ - 1}` of good `i` in
units of the aggregate good, the marginal product of `Q_i` in gross output `H` for `ψ > 1` and
positive outputs.

Source: [X. Gabaix, *The granular origins of aggregate fluctuations* (Appendix B, Proof of
Proposition 4, Step 1, p. 32)][gabaix2009granular]. -/
noncomputable def price (ψ : ℝ) (Q : Fin N → ℝ) (i : Fin N) : ℝ :=
  (∑ j, Q j ^ (1 / ψ)) ^ (ψ - 1) * Q i ^ (1 / ψ - 1)

/-- **TFP.** `Λ = (∑_i A_i^{1/(ψ-1)})^{(ψ-1)/b}` for the firms' productivities `A_i`.

Source: [X. Gabaix, *The granular origins of aggregate fluctuations* (§3, (21),
p. 14)][gabaix2009granular]. -/
noncomputable def tfp (ψ b : ℝ) (A : Fin N → ℝ) : ℝ :=
  (∑ i, A i ^ (1 / (ψ - 1))) ^ ((ψ - 1) / b)

/-- **The planner's optimum.** With productivities `A_i` and capital `K`, the nonnegative
allocation `(K_i, L_i, X_i)` of capital, labor and intermediate inputs, with `∑_i K_i = K`,
maximizes `Y - L^{1/ξ}`, GDP net of the representative agent's disutility of the aggregate
labor `L = ∑_i L_i`, over all such allocations. The agent's utility is `C - L^{1/ξ}` with
consumption `C = Y`.

Source: [X. Gabaix, *The granular origins of aggregate fluctuations* (§3, (18)–(19) and the
planner's program, p. 13)][gabaix2009granular]. -/
def IsPlannerOptimum (α b ψ ξ : ℝ) (A : Fin N → ℝ) (K : ℝ) (k l x : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ k i ∧ 0 ≤ l i ∧ 0 ≤ x i) ∧ ∑ i, k i = K ∧
    ∀ k' l' x' : Fin N → ℝ, (∀ i, 0 ≤ k' i ∧ 0 ≤ l' i ∧ 0 ≤ x' i) → ∑ i, k' i = K →
      gdp ψ (fun i => firmOutput α b (A i) (l' i) (k' i) (x' i)) x' - (∑ i, l' i) ^ (1 / ξ) ≤
        gdp ψ (fun i => firmOutput α b (A i) (l i) (k i) (x i)) x - (∑ i, l i) ^ (1 / ξ)

/-- **The short-run optimum.** Capital `K_i` and the quasi-fixed labor `L_{F,i}` of each firm are
fixed; firm `i`'s labor is `L_i = L_{V,i}^λ L_{F,i}^{1-λ}`, and aggregate labor is
`L = L_V^λ L_F^{1-λ}` with `L_V = ∑_i L_{V,i}` and `L_F = ∑_i L_{F,i}`. The nonnegative variable
labor `L_{V,i}` and intermediate inputs `X_i` maximize `Y - L^{1/ξ}` over all such choices.

That the intermediate inputs adjust in the short run is the reading here, from the source's
`X̂_i = Ŝ_i` in (28).

Source: [X. Gabaix, *The granular origins of aggregate fluctuations* (§3, p. 14, and
Appendix B, Proof of Proposition 4, Step 3, p. 33)][gabaix2009granular]. -/
def IsShortRunOptimum (α b ψ ξ lam : ℝ) (A k lF lV x : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ lV i ∧ 0 ≤ x i) ∧
    ∀ lV' x' : Fin N → ℝ, (∀ i, 0 ≤ lV' i ∧ 0 ≤ x' i) →
      gdp ψ (fun i => firmOutput α b (A i) (lV' i ^ lam * lF i ^ (1 - lam)) (k i) (x' i)) x' -
          ((∑ i, lV' i) ^ lam * (∑ i, lF i) ^ (1 - lam)) ^ (1 / ξ) ≤
        gdp ψ (fun i => firmOutput α b (A i) (lV i ^ lam * lF i ^ (1 - lam)) (k i) (x i)) x -
          ((∑ i, lV i) ^ lam * (∑ i, lF i) ^ (1 - lam)) ^ (1 / ξ)

end Domains.Economics.GranularEconomy
