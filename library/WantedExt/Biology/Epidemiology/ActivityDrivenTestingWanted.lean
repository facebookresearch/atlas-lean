/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ActivityDrivenTesting
public import Domains.Biology.Epidemiology.AwarenessSISThreshold
public import MathlibExt.Analysis.Convex.ConstrainedOptimization
public import MathlibExt.Analysis.ODE.LaSalle

/-!
# Testing threshold for the activity-driven SIS model with quarantine

The population limit concerns individual mean-field probabilities, not sample paths of a
finite stochastic epidemic. The population size tends to infinity at fixed time before the
long-time limit is taken. The finite systems are indexed by `n + 2` to allow every individual
to choose a partner other than themselves. We take recovery to have strictly positive rate:
with zero recovery even a fully quarantined population could remain quarantined forever.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ActivityDrivenTestingWanted

open Domains.Biology.Epidemiology.ActivityDrivenTesting
open MathlibExt.Analysis.Convex.ConstrainedOptimization (simplex)
open MathlibExt.Analysis.ODE (IsForwardInvariant)
open WantedExt.Biology.Epidemiology.AwarenessSISThresholdWanted (LocallyAsymptoticallyStable)
open Filter Set Topology
open scoped BigOperators

/-- **Testing threshold with vaccination and quarantine.** Transmission and severity
probabilities, distancing, vaccination coverage and the three intervention efficacies lie in
`[0, 1]`. Recovery has rate `β > 0` and testing has rate `c ≥ 0`.

The product of the individual probability simplexes is forward invariant, as is the simplex
for the limiting population fractions. Forward solutions exist from every such initial state.
For any sequence of finite mean-field solutions whose initial averages tend to `y(0)`, their
averages tend at each fixed nonnegative time to the limiting solution `y` from that state.

With `Θ = 2(1 - η)(1 - σ)λ(1 - γt v)` and `π = 1 - pq(1 - γq v)`, the threshold is
`Θπ - β`. At or above it every limiting solution from the simplex tends to `(1, 0, 0)`;
strictly above it this equilibrium is locally asymptotically stable relative to the simplex.
Below it the equilibrium `(s, a - β / Θ, (1 - a)(1 - s))`, with `s = (β + c) / (Θπ)` and
`a = βπ / (β + c)`, lies in the simplex with positive mild fraction and attracts every
limiting solution with positive initial mild fraction.

Source: [K. Frieswijk, L. Zino and M. Cao, *Modelling the Effect of Vaccination and Human
Behaviour on the Spread of Epidemic Diseases on Temporal Networks* (ECC 2022,
pp. 2291–2296)][frieswijk2022modelling] (not read; unverified). -/
theorem_wanted testing_threshold (P : Parameters) (c : ℝ)
    (hlam : P.lam ∈ Icc 0 1) (hη : P.η ∈ Icc 0 1) (hσ : P.σ ∈ Icc 0 1)
    (hv : P.v ∈ Icc 0 1) (hγt : P.γt ∈ Icc 0 1) (hpq : P.pq ∈ Icc 0 1)
    (hγq : P.γq ∈ Icc 0 1) (hβ : 0 < P.β) (hc : 0 ≤ c) :
    (∀ n : ℕ, IsForwardInvariant (P.finiteField c (n := n + 2)) {x | ∀ j, x j ∈ simplex 3}) ∧
    (∀ (n : ℕ) (T : ℝ) (x : ℝ → Fin (n + 2) → Fin 3 → ℝ),
      IsIntegralCurveOn x (fun _ => P.finiteField c) (Icc 0 T) →
      (∀ j, x 0 j ∈ simplex 3) → ∀ t ∈ Icc 0 T, ∀ j, x t j ∈ simplex 3) ∧
    IsForwardInvariant (P.limitingField c) (simplex 3) ∧
    (P.testingThreshold < c → LocallyAsymptoticallyStable (P.limitingField c)
      (simplex 3) ![1, 0, 0]) ∧
    (c < P.testingThreshold → P.endemic c ∈ simplex 3 ∧ 0 < P.endemic c 1 ∧
      P.limitingField c (P.endemic c) = 0) ∧
    ∀ y : ℝ → Fin 3 → ℝ, IsIntegralCurveOn y (fun _ => P.limitingField c) (Ici 0) →
      y 0 ∈ simplex 3 →
      (∀ t ≥ 0, y t ∈ simplex 3) ∧
      (∀ x : ∀ n : ℕ, ℝ → Fin (n + 2) → Fin 3 → ℝ,
        (∀ n, IsIntegralCurveOn (x n) (fun _ => P.finiteField c) (Ici 0)) →
        (∀ n j, x n 0 j ∈ simplex 3) →
        Tendsto (fun n => 𝔼 j, x n 0 j) atTop (𝓝 (y 0)) →
        ∀ t ≥ 0, Tendsto (fun n => 𝔼 j, x n t j) atTop (𝓝 (y t))) ∧
      (P.testingThreshold ≤ c → Tendsto y atTop (𝓝 ![1, 0, 0])) ∧
      (c < P.testingThreshold → 0 < y 0 1 → Tendsto y atTop (𝓝 (P.endemic c)))

end WantedExt.Biology.Epidemiology.ActivityDrivenTestingWanted
