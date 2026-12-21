/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Domains.Biology.Epidemiology.HeterogeneousSISMedia

/-! # Unique endemic equilibrium of the network SIS model with media coverage -/

@[expose] public section

namespace WantedExt.Biology.HeterogeneousSISMediaEndemicWanted

open WantedExt.Biology.HeterogeneousSISMediaWanted (Params State degree physicalDomain)

/-- An endemic equilibrium: a physical equilibrium with strictly positive infection in every
degree class. -/
def IsEndemicEquilibrium {n : ℕ} (P : Params n) (z : State n) : Prop :=
  z ∈ physicalDomain n ∧ P.field z = 0 ∧ ∀ k, 0 < z.1 k

/-- Prevalence `∑ k, p k * i k`: the overall infected fraction. -/
def prevalence {n : ℕ} (P : Params n) (i : Fin n → ℝ) : ℝ :=
  ∑ k, P.p k * i k

/-- Prevalence as a function of the edge-infection probability `Theta`, Eq. (8):
`(aβλ - aβλΘ - μm₀) ⟨k⟩ Θ / (aμλ + μωN⟨k⟩Θ)`. -/
noncomputable def prevalenceOfTheta {n : ℕ} (P : Params n) (Theta : ℝ) : ℝ :=
  (P.a * P.beta * P.lambda - P.a * P.beta * P.lambda * Theta - P.mu * P.m0) *
    P.meanDegree * Theta /
    (P.a * P.mu * P.lambda + P.mu * P.omega * (P.N : ℝ) * P.meanDegree * Theta)

/-- Self-consistency map `G` of the edge-infection probability alone, Eq. (10): `theta` with
each `i_k` replaced by the equilibrium formula at edge probability `Theta` and prevalence
`prevalenceOfTheta P Theta`. -/
noncomputable def selfConsistency {n : ℕ} (P : Params n) (Theta : ℝ) : ℝ :=
  (∑ k, degree k * P.p k * (P.a * P.beta * P.lambda * degree k * Theta /
    (P.a * P.beta * P.lambda * degree k * Theta + P.mu * (P.a * P.lambda + degree k * P.m0) +
      P.mu * degree k * P.omega * (P.N : ℝ) * prevalenceOfTheta P Theta))) / P.meanDegree

/-- **Unique endemic equilibrium of the network SIS model with media coverage.** With
degrees `1, …, n`, `n > 0`, nonnegative normalized degree probabilities, positive node count,
positive `β, μ, a, ω, λ` and nonnegative baseline `m₀`: if `R₀ > 1` there is exactly one
endemic equilibrium `E*` (physical, vanishing field, all infected fractions positive); if
`R₀ ≤ 1` there is none. At `E*`, with prevalence `i*` and edge-infection probability `Θ*`,
`M* = (m₀ + ωN i*) / λ`, each `i_k*` is `aβλkΘ* / (aβλkΘ* + μ(aλ + km₀) + μkωN i*)`, `Θ*` lies in
`(0, 1 - μm₀ / (aβλ))`, `i*` equals `prevalenceOfTheta P Θ*` (Eq. (8)), and `Θ*` is the unique
positive fixed point of the self-consistency map `G` of `Θ` alone (Eq. (10)) obtained by
substituting the `i_k*` formulas with `i*` expressed through `Θ` into
`Θ = ⟨k⟩⁻¹ ∑ₖ k p(k) i_k*`.

Source: Y. Wang, J. Cao, Z. Jin, H. Zhang and G.-Q. Sun, "Impact of media coverage on epidemic
spreading in complex networks", Physica A 392(23) (2013), 5824–5835, §3.2, Eqs. (5)–(12) and
Theorem 3, https://doi.org/10.1016/j.physa.2013.07.067, for the case `R₀ > 1`; the source does
not state the case `R₀ ≤ 1`. -/
theorem_wanted endemicEquilibrium (n : ℕ) (hn : 0 < n) (P : Params n)
    (hp : ∀ k, 0 ≤ P.p k) (hsum : ∑ k, P.p k = 1) (hN : 0 < P.N)
    (hbeta : 0 < P.beta) (hmu : 0 < P.mu) (ha : 0 < P.a)
    (homega : 0 < P.omega) (hlambda : 0 < P.lambda) (hm0 : 0 ≤ P.m0) :
    (1 < P.reproductionNumber →
      (∃! E : State n, IsEndemicEquilibrium P E) ∧
      ∀ E : State n, IsEndemicEquilibrium P E →
        let I := prevalence P E.1
        let Theta := P.theta E.1
        E.2 = (P.m0 + P.omega * (P.N : ℝ) * I) / P.lambda ∧
        (∀ k, E.1 k = P.a * P.beta * P.lambda * degree k * Theta /
          (P.a * P.beta * P.lambda * degree k * Theta + P.mu * (P.a * P.lambda + degree k * P.m0) +
            P.mu * degree k * P.omega * (P.N : ℝ) * I)) ∧
        Theta ∈ Set.Ioo 0 (1 - P.mu * P.m0 / (P.a * P.beta * P.lambda)) ∧
        I = prevalenceOfTheta P Theta ∧
        Theta = selfConsistency P Theta ∧
        ∀ Phi : ℝ, 0 < Phi → selfConsistency P Phi = Phi → Phi = Theta) ∧
    (P.reproductionNumber ≤ 1 → ¬ ∃ E : State n, IsEndemicEquilibrium P E)

end WantedExt.Biology.HeterogeneousSISMediaEndemicWanted
