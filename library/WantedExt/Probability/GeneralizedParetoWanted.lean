/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Probability.HellySelection

namespace WantedExt.Probability.GeneralizedPareto

/-- The generalized Pareto cumulative distribution function with real shape `ξ`
and positive scale `β`: `H y = 0` for `y < 0`; for `y ≥ 0`,
`H y = 1 - Real.exp (-y / β)` when `ξ = 0`, and
`H y = 1 - Real.rpow (1 + ξ * y / β) (-1 / ξ)` when `ξ ≠ 0` and
`0 < 1 + ξ * y / β`; for `ξ < 0` it equals one at and beyond the finite upper
endpoint `-β / ξ`, i.e. `H y = 1` for `-β / ξ ≤ y`.
It takes values in `[0, 1]`; the `StieltjesFunction` bundle supplies monotonicity
and right continuity, and `ProbabilityTheory.IsDistributionFunction` supplies the
limits at infinity.

Sources: [QRM Tutorial, *Extreme value theory*, §5.2.1, Definition 5.12][qrm];
[Richard A. Davis, *Extreme Value Theory in Time Series Analysis*, Strasbourg (2008),
slide 15][davis].

[qrm]: https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=21
[davis]: https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf#page=7 -/
public def_wanted generalizedParetoDistributionFunction (ξ β : ℝ) (hβ : 0 < β) :
    { H : StieltjesFunction ℝ //
      ProbabilityTheory.IsDistributionFunction H ∧
      (∀ y : ℝ, H y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y : ℝ, y < 0 → H y = 0) ∧
      (∀ y : ℝ, 0 ≤ y → ξ = 0 → H y = 1 - Real.exp (-y / β)) ∧
      (∀ y : ℝ, 0 ≤ y → ξ ≠ 0 → 0 < 1 + ξ * y / β →
        H y = 1 - Real.rpow (1 + ξ * y / β) (-1 / ξ)) ∧
      (∀ y : ℝ, ξ < 0 → -β / ξ ≤ y → H y = 1) }

end WantedExt.Probability.GeneralizedPareto
