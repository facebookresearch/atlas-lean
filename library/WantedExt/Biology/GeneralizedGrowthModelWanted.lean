/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace WantedExt.Biology.GeneralizedGrowthModelWanted

open Filter Topology

/-- **Explicit solution of the generalized-growth model.** For `r > 0`, `0 ≤ p ≤ 1`
and `C₀ > 0`, a positive cumulative-case curve satisfying `C' = r * C ^ p` and
`C(0) = C₀` on nonnegative time is `C₀ * exp (r * t)` when `p = 1`, and
`(C₀ ^ (1 - p) + (1 - p) * r * t) ^ (1 / (1 - p))` when `p < 1`.
At `p = 0`, incidence is the constant `r` and cumulative cases are `C₀ + r * t`.
For `0 < p < 1`, the ratios of cumulative cases to `t ^ (1 / (1 - p))` and
incidence to `t ^ (p / (1 - p))` tend respectively to
`((1 - p) * r) ^ (1 / (1 - p))` and `r * ((1 - p) * r) ^ (p / (1 - p))`.
Derivatives are taken on `[0, ∞)`, one-sided at `0`, and the incidence is that derivative.

Viboud, Simonsen and Chowell (2016, Sec. 2.2) give the solution
`C(t) = (r * t / m + C₀ ^ (1 / m)) ^ m`, a polynomial of degree `m`, for `p = 1 - 1 / m`
with `m` a positive integer; the closed form for real `p` and the limits follow by
separating variables.

Sources: G. Chowell, "Fitting dynamic models to epidemic outbreaks with quantified
uncertainty: A primer for parameter uncertainty, identifiability, and forecasts",
Infectious Disease Modelling 2(3) (2017), 379–398, §2.1.1, Eq. (1),
<https://doi.org/10.1016/j.idm.2017.08.001>;
C. Viboud, L. Simonsen and G. Chowell, "A generalized-growth model to characterize
the early ascending phase of infectious disease outbreaks", Epidemics 15 (2016), 27–37,
Sec. 2.2. -/
theorem_wanted generalizedGrowth_explicitSolution (C : ℝ → ℝ) (r p C₀ : ℝ)
    (hr : 0 < r) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hC₀ : 0 < C₀)
    (hpositive : ∀ t ∈ Set.Ici (0 : ℝ), 0 < C t) (hinitial : C 0 = C₀)
    (hode : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt C (r * C t ^ p) (Set.Ici 0) t) :
    (p = 1 → ∀ t ∈ Set.Ici (0 : ℝ), C t = C₀ * Real.exp (r * t)) ∧
    (p < 1 → ∀ t ∈ Set.Ici (0 : ℝ),
      C t = (C₀ ^ (1 - p) + (1 - p) * r * t) ^ (1 / (1 - p))) ∧
    (p = 0 → ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt C r (Set.Ici 0) t ∧ C t = C₀ + r * t) ∧
    (0 < p → p < 1 →
      Tendsto (fun t : ℝ => C t / t ^ (1 / (1 - p))) atTop
        (𝓝 (((1 - p) * r) ^ (1 / (1 - p)))) ∧
      Tendsto (fun t : ℝ => derivWithin C (Set.Ici 0) t / t ^ (p / (1 - p))) atTop
        (𝓝 (r * ((1 - p) * r) ^ (p / (1 - p)))))

end WantedExt.Biology.GeneralizedGrowthModelWanted
