/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation

/-!
# Testing threshold for a polarized, partially vaccinated population

The thermodynamic mean-field model of Frieswijk, Zino and Cao, arXiv:2209.08045,
uses population-normalized fractions. The four coordinates are infectious and quarantined
non-vaccinated individuals, followed by infectious and quarantined vaccinated individuals.
Susceptible fractions are recovered from the two conserved subpopulation sizes.
-/

@[expose] public section

namespace WantedExt.Biology.PolarizedEpidemicTestingWanted

open Filter Topology

/-- Physical states `(Iₙ, Qₙ, Iᵥ, Qᵥ)`, normalized by total population size;
`Sₙ = 1 - v - Iₙ - Qₙ` and `Sᵥ = v - Iᵥ - Qᵥ` are nonnegative. -/
def admissibleStates (v : ℝ) : Set (Fin 4 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ x 0 + x 1 ≤ 1 - v ∧ x 2 + x 3 ≤ v}

/-- The mean-field vector field of equation (16) on `(Iₙ, Qₙ, Iᵥ, Qᵥ)`, with
`Sₙ = 1 - v - Iₙ - Qₙ` and `Sᵥ = v - Iᵥ - Qᵥ` (Remark 4). With
`cₙ = 2 λ Sₙ ((θ / (1 - v) + 1 - θ) (1 - σ_n) Iₙ + (1 - θ) (1 - σ_v) Iᵥ)` and
`cᵥ = 2 λ (1 - γ_t) Sᵥ ((1 - θ) (1 - σ_n) Iₙ + (θ / v + 1 - θ) (1 - σ_v) Iᵥ)`, its components are
`(1 - p_q) cₙ - (β + τ) Iₙ`, `p_q cₙ + τ Iₙ - β Qₙ`, `(1 - p_q (1 - γ_q)) cᵥ - (β + τ) Iᵥ` and
`p_q (1 - γ_q) cᵥ + τ Iᵥ - β Qᵥ`. The factor `2` accounts for contacts initiated by either
individual. -/
noncomputable def meanField (v θ lam p_q γ_t γ_q σ_n σ_v β τ : ℝ)
    (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let c_n := 2 * lam * (1 - v - x 0 - x 1) *
    ((θ / (1 - v) + 1 - θ) * (1 - σ_n) * x 0 + (1 - θ) * (1 - σ_v) * x 2)
  let c_v := 2 * lam * (1 - γ_t) * (v - x 2 - x 3) *
    ((1 - θ) * (1 - σ_n) * x 0 + (θ / v + 1 - θ) * (1 - σ_v) * x 2)
  ![(1 - p_q) * c_n - (β + τ) * x 0,
    p_q * c_n + τ * x 0 - β * x 1,
    (1 - p_q * (1 - γ_q)) * c_v - (β + τ) * x 2,
    p_q * (1 - γ_q) * c_v + τ * x 2 - β * x 3]

/-- The quantity `ξ` of equation (18): `(1 - p_q) (1 - σ_n) (θ + (1 - θ) (1 - v)) +
(1 - γ_t) (1 - p_q (1 - γ_q)) (1 - σ_v) (θ + (1 - θ) v)`. -/
noncomputable def xi (v θ p_q γ_t γ_q σ_n σ_v : ℝ) : ℝ :=
  (1 - p_q) * (1 - σ_n) * (θ + (1 - θ) * (1 - v)) +
    (1 - γ_t) * (1 - p_q * (1 - γ_q)) * (1 - σ_v) * (θ + (1 - θ) * v)

/-- The critical testing rate `τ̄` of equation (17):
`λ ξ - β + λ √(ξ ^ 2 - 4 θ (1 - γ_t) (1 - p_q) (1 - p_q (1 - γ_q)) (1 - σ_n) (1 - σ_v))`, with
`ξ` as in `xi`. -/
noncomputable def testingThreshold (v θ lam p_q γ_t γ_q σ_n σ_v β : ℝ) : ℝ :=
  let ξ := xi v θ p_q γ_t γ_q σ_n σ_v
  lam * ξ - β + lam * Real.sqrt (ξ ^ 2 -
    4 * θ * (1 - γ_t) * (1 - p_q) * (1 - p_q * (1 - γ_q)) * (1 - σ_n) * (1 - σ_v))

/-- Local asymptotic stability of the disease-free state `0` in the physical state space:
forward solutions exist and stay physical, `0` is Lyapunov stable, and all sufficiently
close physical initial states converge to `0`. Solutions use the derivative within
`[0, ∞)` at time zero, and distances use the sup norm on the four fractions. -/
def DiseaseFreeLocallyAsymptoticallyStable (v : ℝ) (F : (Fin 4 → ℝ) → Fin 4 → ℝ) : Prop :=
  F 0 = 0 ∧
    (∀ y ∈ admissibleStates v, ∃ x : ℝ → Fin 4 → ℝ,
      x 0 = y ∧ IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) ∧
        ∀ t, 0 ≤ t → x t ∈ admissibleStates v) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 4 → ℝ,
      IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) → x 0 ∈ admissibleStates v →
        dist (x 0) 0 < δ → ∀ t, 0 ≤ t → dist (x t) 0 < ε) ∧
    ∃ δ > 0, ∀ x : ℝ → Fin 4 → ℝ,
      IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) → x 0 ∈ admissibleStates v →
        dist (x 0) 0 < δ → Tendsto x atTop (𝓝 0)

/-- **Epidemic testing threshold.** For the mean-field dynamics in the large-population
limit, every nonnegative testing rate above `τ̄` makes the disease-free equilibrium locally
asymptotically stable. If recovery exceeds `λξ` plus `λ` times the square-root term, every
nonnegative testing rate works, including zero. With no homophily, `τ̄` is equation (20).
The transmission and severity effects of vaccination are separate parameters.

The hypotheses require both subpopulations to be nonempty
(`0 < v < 1`), homophily satisfies `0 ≤ θ < 1`, recovery is strictly positive, and
transmission, severity, vaccine effectiveness and responsibility are probabilities.
The dynamics are equation (16), with the conservation laws of Remark 4; this states
stability within the physical state space of the limiting mean-field system.

Source: Kathinka Frieswijk, Lorenzo Zino and Ming Cao, "A Polarized Temporal Network Model
to Study the Spread of Recurrent Epidemic Diseases in a Partially Vaccinated Population",
arXiv (2022), Sections III–IV, Theorem 1 and the following remark and corollary,
https://doi.org/10.48550/arXiv.2209.08045. Published in IEEE Transactions on Network Science
and Engineering 10(6) (2023), https://doi.org/10.1109/TNSE.2023.3272472;
locators refer to the arXiv version. -/
theorem_wanted diseaseFree_testingThreshold (v θ lam p_q γ_t γ_q σ_n σ_v β : ℝ)
    (hv : v ∈ Set.Ioo 0 1) (hθ : θ ∈ Set.Ico 0 1)
    (h_lam : lam ∈ Set.Icc 0 1) (hp_q : p_q ∈ Set.Icc 0 1)
    (hγ_t : γ_t ∈ Set.Icc 0 1) (hγ_q : γ_q ∈ Set.Icc 0 1)
    (hσ_n : σ_n ∈ Set.Icc 0 1) (hσ_v : σ_v ∈ Set.Icc 0 1) (hβ : 0 < β) :
    (∀ τ : ℝ, 0 ≤ τ → testingThreshold v θ lam p_q γ_t γ_q σ_n σ_v β < τ →
      DiseaseFreeLocallyAsymptoticallyStable v (meanField v θ lam p_q γ_t γ_q σ_n σ_v β τ)) ∧
    (testingThreshold v θ lam p_q γ_t γ_q σ_n σ_v 0 < β →
      ∀ τ : ℝ, 0 ≤ τ →
        DiseaseFreeLocallyAsymptoticallyStable v (meanField v θ lam p_q γ_t γ_q σ_n σ_v β τ)) ∧
    (θ = 0 → testingThreshold v θ lam p_q γ_t γ_q σ_n σ_v β =
      2 * lam * (1 - p_q) * (1 - v) * (1 - σ_n) +
        2 * lam * (1 - γ_t) * v * (1 - p_q * (1 - γ_q)) * (1 - σ_v) - β)

end WantedExt.Biology.PolarizedEpidemicTestingWanted
