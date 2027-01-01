/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace MathlibExt.Economics.PoissonLogBilinearMortalityWanted

/-- **The Poisson log-bilinear mortality model.**
For finite sets `X` and `T` of integer ages and calendar years, `D x t` observed deaths
and `E x t > 0` person-years of exposure in cell `(x, t)`, and real parameters
`α x`, `β x`, `κ t` subject to the identifying constraints `∑ t, κ t = 0` and
`∑ x, β x = 1`, the model specifies the force of mortality
`μ x t = Real.exp (α x + β x * κ t)`, constant on each age-year square
(`muCont` agrees with `μ x t` on `[(x : ℤ), (x : ℤ) + 1)` in each year `t`), the one-year
survival probability `p x t = Real.exp (-μ x t)`, Poisson deaths in each cell with mean
`E x t * μ x t` (`law x t` is that Poisson law), the sum
`L = ∑ x, ∑ t, (D x t * (α x + β x * κ t) - E x t * Real.exp (α x + β x * κ t))`,
and the identity for the sum of marginal Poisson log-likelihoods (the joint log-likelihood
under cell independence)
`∑ x, ∑ t, Real.log ((law x t).real {D x t}) = L + C` where `C` is the
parameter-independent constant
`∑ x, ∑ t, (D x t * Real.log (E x t) - Real.log ((D x t).factorial : ℝ))`
depending only on `D` and `E`.

Source: N. Brouhns, M. Denuit and J. K. Vermunt, "A Poisson log-bilinear regression
approach to the construction of projected lifetables", Insurance: Mathematics and
Economics 31(3):373–393, 2002, https://doi.org/10.1016/S0167-6687(02)00185-3,
Section 2.1–2.2, (2.1) and the formula for `p_x(t)`; Section 3.1, constraints (3.2);
Section 4.1–4.2, model (4.1) and its log-likelihood. -/
def_wanted poissonLogBilinearMortalityModel
    (X T : Finset ℤ) (D : ↥X → ↥T → ℕ) (E : ↥X → ↥T → ℝ)
    (hE : ∀ x : ↥X, ∀ t : ↥T, 0 < E x t)
    (α β : ↥X → ℝ) (κ : ↥T → ℝ)
    (hκ : ∑ t : ↥T, κ t = 0) (hβ : ∑ x : ↥X, β x = 1) :
    { M : (↥X → ↥T → ℝ) × (↥X → ↥T → ℝ) × (ℝ → ↥T → ℝ) ×
        (↥X → ↥T → ℝ≥0) × (↥X → ↥T → Measure ℕ) × ℝ //
      let μ := M.1
      let p := M.2.1
      let muCont := M.2.2.1
      let rate := M.2.2.2.1
      let law := M.2.2.2.2.1
      let L := M.2.2.2.2.2
      (∀ x : ↥X, ∀ t : ↥T, μ x t = Real.exp (α x + β x * κ t)) ∧
      (∀ x : ↥X, ∀ t : ↥T, p x t = Real.exp (-μ x t)) ∧
      (∀ x : ↥X, ∀ t : ↥T, ∀ τ : ℝ, 0 ≤ τ → τ < 1 →
        muCont (((x : ℤ) : ℝ) + τ) t = μ x t) ∧
      (∀ x : ↥X, ∀ t : ↥T, (rate x t : ℝ) = E x t * μ x t) ∧
      (∀ x : ↥X, ∀ t : ↥T,
        law x t = ProbabilityTheory.poissonMeasure (rate x t)) ∧
      (L = ∑ x : ↥X, ∑ t : ↥T,
        ((D x t : ℝ) * (α x + β x * κ t) -
          E x t * Real.exp (α x + β x * κ t))) ∧
      ((∑ x : ↥X, ∑ t : ↥T, Real.log ((law x t).real {D x t})) =
        L + ∑ x : ↥X, ∑ t : ↥T,
          ((D x t : ℝ) * Real.log (E x t) - Real.log ((D x t).factorial : ℝ))) }

end MathlibExt.Economics.PoissonLogBilinearMortalityWanted
