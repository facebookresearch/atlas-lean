/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.RossMacdonaldQuarantine

/-!
# Stability and backward bifurcation of the Ross–Macdonald model with quarantine

Statements about the model of `Domains.Biology.Epidemiology.RossMacdonaldQuarantine`, the
Ross–Macdonald malaria model with a compartment of quarantined humans who receive a fraction
`1 - σ` of the bites:

* `disease_free_locallyAsymptoticallyStable`, `disease_free_not_stable` and
  `disease_free_globallyAsymptoticallyStable`: the disease-free equilibrium is locally
  asymptotically stable if `R₁₀ < 1`, unstable if `R₁₀ > 1`, and globally asymptotically stable on
  `Ω` if `R₀ ≤ 1`;
* `exists_small_endemic_equilibria` and `no_small_endemic_equilibrium_above_critical`: if
  `a c (θ γ₁ (1 - σ) + γ₂) + μ (θ γ₁ (1 - 2σ) + γ₂) < 0` at the critical ratio `m*` of mosquitoes
  to humans (`R₁₀ = 1`), the model undergoes a backward bifurcation there: for every `m` slightly
  below `m*`, so with `R₁₀ < 1`, there are two endemic equilibria, one of them unstable and
  arbitrarily close to the disease-free equilibrium, and for `m` slightly above `m*` there is none
  close to it;
* `card_endemic_le_two`: there are at most two endemic equilibria;
* `uniformly_persistent`: the disease persists uniformly when `R₁₀ > 1`.

Not stated here: the analogue for bilinear (mass-action) incidence (the source's Theorems 5–6),
whose reproduction number `R₂₀` the page does not define.

## References

* X. Jin, S. Jin, D. Gao, *Mathematical analysis of the Ross–Macdonald model with quarantine*,
  Bulletin of Mathematical Biology 82 (2020), no. 47,
  <https://doi.org/10.1007/s11538-020-00723-0> (PMC7117789): Theorems 2–4 and Proposition 1.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.RossMacdonaldQuarantineWanted

open Filter Set
open Domains.Biology.Epidemiology.RossMacdonaldQuarantine

/-- **The disease-free equilibrium is locally asymptotically stable if `R₁₀ < 1`.** For
parameters in their ranges (`Params.IsValid`) with `R₁₀ < 1`, the disease-free equilibrium `0` of
the model is locally asymptotically stable: every solution on `[0, ∞)` that starts close enough to
`0` stays close to `0` and tends to `0`.

Source: Jin–Jin–Gao (2020), Theorem 2. -/
public theorem_wanted disease_free_locallyAsymptoticallyStable (p : Params) (hp : p.IsValid)
    (hR : p.R₁₀ < 1) : p.IsLocallyAsymptoticallyStable univ 0

/-- **The disease-free equilibrium is unstable if `R₁₀ > 1`.** For parameters in their ranges with
`R₁₀ > 1`, the disease-free equilibrium `0` is not stable relative to `Ω`: there is `ε > 0` such
that solutions in `Ω` starting arbitrarily close to `0` leave the `ε`-ball around `0`.

Source: Jin–Jin–Gao (2020), Theorem 2. -/
public theorem_wanted disease_free_not_stable (p : Params) (hp : p.IsValid) (hR : 1 < p.R₁₀) :
    ¬ p.IsStable p.Omega 0

/-- **The disease-free equilibrium is globally asymptotically stable if `R₀ ≤ 1`.** For
parameters in their ranges with `R₀ ≤ 1`, where `R₀` is `R₁₀` with `σ = 0` (so `R₁₀ ≤ R₀`,
`Params.R₁₀_le_R₀`), the disease-free equilibrium `0` is stable relative to `Ω` and every solution
that starts in `Ω` tends to `0`.

Source: Jin–Jin–Gao (2020), Theorem 2. -/
public theorem_wanted disease_free_globallyAsymptoticallyStable (p : Params) (hp : p.IsValid)
    (hR : p.R₀ ≤ 1) : p.IsGloballyAsymptoticallyStable p.Omega 0

/-- **Backward bifurcation at `R₁₀ = 1`.** Let the parameters be in their ranges with `R₁₀ = 1`,
that is, the ratio `m* = V / H` of mosquitoes to humans is critical, and
`a c (θ γ₁ (1 - σ) + γ₂) + μ (θ γ₁ (1 - 2σ) + γ₂) < 0` (which requires `σ > 1/2`). Then for every
`ε > 0` there is `δ > 0` such that for every ratio `m` with `m* - δ < m < m*`, so with `R₁₀ < 1`,
the model with the ratio `m` (`Params.withRatio`, the other parameters and `H` unchanged) has two
distinct endemic equilibria, one at distance less than `ε` from the disease-free equilibrium `0`
and not stable relative to `Ω`. At these `m` the source's Theorem 2 makes the disease-free
equilibrium locally asymptotically stable: it coexists with endemic equilibria.

Source: Jin–Jin–Gao (2020), Theorem 3 and Proposition 1 (iii): the source takes the ratio
`m = V / H` as the bifurcation parameter and applies Theorem 4.1 of Castillo-Chavez and Song,
*Dynamical models of tuberculosis and their applications*, Math. Biosci. Eng. 1 (2004). The
page states backward bifurcation and, from Proposition 1, up to two endemic equilibria for
`R₁₀ < 1`. -/
public theorem_wanted exists_small_endemic_equilibria (p : Params) (hp : p.IsValid)
    (hR : p.R₁₀ = 1)
    (hineq : p.a * p.c * (p.θ * p.γ₁ * (1 - p.σ) + p.γ₂) +
      p.μ * (p.θ * p.γ₁ * (1 - 2 * p.σ) + p.γ₂) < 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ m, p.V / p.H - δ < m → m < p.V / p.H →
      ∃ e₁ e₂, e₁ ≠ e₂ ∧ (p.withRatio m).IsEndemic e₁ ∧ (p.withRatio m).IsEndemic e₂ ∧
        dist e₁ 0 < ε ∧ ¬ (p.withRatio m).IsStable (p.withRatio m).Omega e₁

/-- **No small endemic equilibrium just above the critical ratio.** Under the hypotheses of
`exists_small_endemic_equilibria`, there are `ε₀ > 0` and `δ > 0` such that for every ratio `m`
with `m* < m < m* + δ`, so with `R₁₀ > 1`, every endemic equilibrium of the model with the ratio
`m` is at distance at least `ε₀` from the disease-free equilibrium `0`: the bifurcating branch of
small endemic equilibria exists only for `m < m*`.

Source: Jin–Jin–Gao (2020), Theorem 3, through Theorem 4.1 of Castillo-Chavez and Song (2004),
and the roots of the quadratic equation of Proposition 1. -/
public theorem_wanted no_small_endemic_equilibrium_above_critical (p : Params) (hp : p.IsValid)
    (hR : p.R₁₀ = 1)
    (hineq : p.a * p.c * (p.θ * p.γ₁ * (1 - p.σ) + p.γ₂) +
      p.μ * (p.θ * p.γ₁ * (1 - 2 * p.σ) + p.γ₂) < 0) :
    ∃ ε₀ > 0, ∃ δ > 0, ∀ m, p.V / p.H < m → m < p.V / p.H + δ →
      ∀ e, (p.withRatio m).IsEndemic e → ε₀ ≤ dist e 0

/-- **At most two endemic equilibria.** For parameters in their ranges, the model has at most two
endemic equilibria.

Source: Jin–Jin–Gao (2020), Proposition 1, which counts them by the roots of a quadratic equation
in the force of infection on humans. -/
public theorem_wanted card_endemic_le_two (p : Params) (hp : p.IsValid) :
    ∃ s : Finset (Fin 3 → ℝ), s.card ≤ 2 ∧ ∀ e, p.IsEndemic e → e ∈ s

/-- **Uniform persistence if `R₁₀ > 1`.** For parameters in their ranges with `R₁₀ > 1` and
`θ > 0` there is `ε > 0` such that every solution that starts in `Ω` at a state other than `0` has
all three components with `lim inf` greater than `ε`, provided `σ < 1` or the initial state has an
infectious human or mosquito.

Source: Jin–Jin–Gao (2020), Theorem 4, which states it for every solution starting in `Ω \ {E₀}`.
The source's irreducibility argument needs `θ > 0` and `σ < 1`; the source does not prove the case
`σ = 1`. -/
public theorem_wanted uniformly_persistent (p : Params) (hp : p.IsValid) (hR : 1 < p.R₁₀)
    (hθ : 0 < p.θ) :
    ∃ ε > 0, ∀ x, p.IsSolution x → x 0 ∈ p.Omega → x 0 ≠ 0 →
      (p.σ < 1 ∨ x 0 0 ≠ 0 ∨ x 0 2 ≠ 0) → ∀ i, ε < liminf (fun t => x t i) atTop

end WantedExt.Biology.Epidemiology.RossMacdonaldQuarantineWanted
