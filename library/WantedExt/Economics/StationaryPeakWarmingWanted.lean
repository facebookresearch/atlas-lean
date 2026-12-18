/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.CumulativeEmissions
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

namespace WantedExt.Economics.StationaryPeakWarmingWanted

open MathlibExt.Economics.CumulativeEmissionsWanted

noncomputable def stationaryWarming (ρ n η g ε ζ γ φ ϕ : ℝ) : ℝ :=
  ζ * (effectiveDiscount ρ n η g * φ / ϕ) /
    (ε ^ 2 * ζ ^ 2 * γ / ((ρ - n + ε) * ε * ϕ))

/-- **Peak warming at the stationary point when warming is linear in cumulative emissions.**

Let all parameters be real, with `ε, ζ, γ, φ, ϕ, η > 0`, `η ≠ 1`, and `ρ > n`.
Write `a = effectiveDiscount ρ n η gtilde`,
`b = ε²ζ²γ / ((ρ - n + ε)(ε + ϑ)ϕ)`, and `c = aφ/ϕ`.
The quantitative content of the approximation assumptions is imposed explicitly:
at a time `tstar`, the cumulative-emissions path satisfies `S'' = aS' + bS - c`,
and `Tstar = εζS(tstar)/(ε + ϑ)`. These reductions are hypotheses, rather than
consequences asserted here of the model's first-order conditions.

Suppose `ϑ = 0`, `gtilde = g`, and `S'` and `S''` both exist and vanish at `tstar`.
Then
`S(tstar) = ((ρ - n + ε)/ε) (effectiveDiscount ρ n η g * φ)/(ζ²γ)` and
`Tstar = ζS(tstar) = ((ρ - n + ε)/ε) (effectiveDiscount ρ n η g * φ)/(ζγ)`.
The helper `stationaryWarming` denotes `ζc/b` with `ϑ = 0` and `gtilde = g`.
It equals `Tstar`, is unchanged by replacing `ϕ` by any positive value, and,
for every positive factor `r`, multiplying `φ` by `r` multiplies it by `r`,
while multiplying either `ζ` or `γ` by `r` divides it by `r`.
When `Tstar > 0` and `r > 1`, these give a strict rise in `φ` and strict falls
in `ζ` and `γ`. No positivity of `effectiveDiscount` is inferred for arbitrary `g`.
For every positive adjustment rate `e`, the delay factor has absolute error
`|(ρ - n + e)/e - 1| = (ρ - n)/e`, and tends to `1` as `e → +∞`.
The source calls this stationary value optimal peak warming; this statement
makes no assertion of path optimality, trajectory maximality, or convergence.

Source: S. Dietz and F. Venmans, "Cumulative carbon emissions and economic
policy: in search of general principles", Journal of Environmental Economics and
Management 96:108–129, 2019, https://doi.org/10.1016/j.jeem.2019.04.003;
Sections 2–3, Proposition 1 (equation (28)), and Table 3. -/
public theorem_wanted cumulativeEmissions_stationaryPeakWarming
    (ε ζ γ φ ϕ n g ρ η : ℝ)
    (hε : 0 < ε) (hζ : 0 < ζ) (hγ : 0 < γ) (hφ : 0 < φ) (hϕ : 0 < ϕ)
    (hη : 0 < η) (hη1 : η ≠ 1) (hρ : n < ρ)
    (gtilde ϑ tstar Tstar : ℝ) (S : ℝ → ℝ)
    (hgtilde : gtilde = g) (hϑ : ϑ = 0)
    (hS : HasDerivAt S 0 tstar)
    (hS' : HasDerivAt (deriv S) 0 tstar)
    (hReduced : deriv (deriv S) tstar =
      effectiveDiscount ρ n η gtilde * deriv S tstar +
        ε ^ 2 * ζ ^ 2 * γ / ((ρ - n + ε) * (ε + ϑ) * ϕ) * S tstar -
          effectiveDiscount ρ n η gtilde * φ / ϕ)
    (hTemperature : Tstar = ε * ζ * S tstar / (ε + ϑ)) :
    S tstar = (ρ - n + ε) / ε *
      (effectiveDiscount ρ n η g * φ / (ζ ^ 2 * γ)) ∧
    Tstar = ζ * S tstar ∧
    Tstar = (ρ - n + ε) / ε *
      (effectiveDiscount ρ n η g * φ / (ζ * γ)) ∧
    stationaryWarming ρ n η g ε ζ γ φ ϕ = Tstar ∧
    (∀ ϕ' : ℝ, 0 < ϕ' → stationaryWarming ρ n η g ε ζ γ φ ϕ' = Tstar) ∧
    (∀ r : ℝ, 0 < r →
      stationaryWarming ρ n η g ε ζ γ (r * φ) ϕ = r * Tstar ∧
      stationaryWarming ρ n η g ε (r * ζ) γ φ ϕ = Tstar / r ∧
      stationaryWarming ρ n η g ε ζ (r * γ) φ ϕ = Tstar / r) ∧
    (∀ r : ℝ, 1 < r → 0 < Tstar →
      Tstar < stationaryWarming ρ n η g ε ζ γ (r * φ) ϕ ∧
      stationaryWarming ρ n η g ε (r * ζ) γ φ ϕ < Tstar ∧
      stationaryWarming ρ n η g ε ζ (r * γ) φ ϕ < Tstar) ∧
    (∀ e : ℝ, 0 < e → |(ρ - n + e) / e - 1| = (ρ - n) / e) ∧
    Filter.Tendsto (fun e : ℝ => (ρ - n + e) / e) Filter.atTop (nhds 1)

end WantedExt.Economics.StationaryPeakWarmingWanted
