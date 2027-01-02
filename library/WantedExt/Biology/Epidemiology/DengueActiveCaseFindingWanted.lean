/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.AwarenessSISThreshold
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Dengue transmission with active case finding

The state order is `(Sv, Ev, Iv, Sh₁, Sh₂, Eh, Ah, Ih, Ph, Rh)`. The two susceptible human
classes differ in exposure, and notified cases `Ph` no longer transmit. The infected block
has order `(Ev, Iv, Eh, Ah, Ih, Ph)`.
-/

namespace WantedExt.Biology.Epidemiology.DengueActiveCaseFindingWanted

open Filter Set
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)
open WantedExt.Biology.Epidemiology.AwarenessSISThresholdWanted
  (LocallyAsymptoticallyStable Unstable)

/-- Recruitment `π`, natural mortality `μ` and incubation `γ` for mosquitoes (`v`) and humans
(`h`); biting rate `β` and transmission probabilities `αv` from mosquitoes and `αh` from humans.
The high-risk share is `r`, low-risk susceptibility is scaled by `θ`, and the asymptomatic
share `ρ` has relative infectiousness `lam`. Case finding has rates `p₁, p₂` in `Ah, Ih`,
with additional notification `η` in `Ih`. Recovery rates are `q₁, q₂, q₃` in `Ah, Ih, Ph`,
and `δ` is excess mortality in `Ph`. -/
private structure Params where
  πv : ℝ
  μv : ℝ
  γv : ℝ
  πh : ℝ
  μh : ℝ
  γh : ℝ
  β : ℝ
  αv : ℝ
  αh : ℝ
  r : ℝ
  θ : ℝ
  ρ : ℝ
  lam : ℝ
  p₁ : ℝ
  p₂ : ℝ
  η : ℝ
  q₁ : ℝ
  q₂ : ℝ
  q₃ : ℝ
  δ : ℝ

/-- Positive parameters, with transmission probabilities at most one and `r, θ, ρ` below one. -/
private def Params.Admissible (p : Params) : Prop :=
  0 < p.πv ∧ 0 < p.μv ∧ 0 < p.γv ∧ 0 < p.πh ∧ 0 < p.μh ∧ 0 < p.γh ∧ 0 < p.β ∧
  p.αv ∈ Ioc 0 1 ∧ p.αh ∈ Ioc 0 1 ∧ p.r ∈ Ioo 0 1 ∧ p.θ ∈ Ioo 0 1 ∧ p.ρ ∈ Ioo 0 1 ∧
  0 < p.lam ∧ 0 < p.p₁ ∧ 0 < p.p₂ ∧ 0 < p.η ∧ 0 < p.q₁ ∧ 0 < p.q₂ ∧ 0 < p.q₃ ∧ 0 < p.δ

/-- Total human population, including notified and recovered individuals. -/
private def humans (x : Fin 10 → ℝ) : ℝ := x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9

/-- Nonnegative counts with a nonzero denominator in the two incidence rates. -/
private def feasible : Set (Fin 10 → ℝ) := {x | 0 ≤ x ∧ 0 < humans x}

/-- Compartment rates. Recruitment is split between the two susceptible human classes;
only infectious mosquitoes and unnotified infectious humans cause new exposures. -/
private noncomputable def Params.field (p : Params) (x : Fin 10 → ℝ) : Fin 10 → ℝ :=
  let v := p.β * p.αh * x 0 * (x 7 + p.lam * x 6) / humans x
  let h := p.β * p.αv * x 2 / humans x
  ![p.πv - v - p.μv * x 0,
    v - (p.γv + p.μv) * x 1,
    p.γv * x 1 - p.μv * x 2,
    p.r * p.πh - (h + p.μh) * x 3,
    (1 - p.r) * p.πh - (p.θ * h + p.μh) * x 4,
    h * (x 3 + p.θ * x 4) - (p.γh + p.μh) * x 5,
    p.ρ * p.γh * x 5 - (p.μh + p.q₁ + p.p₁) * x 6,
    (1 - p.ρ) * p.γh * x 5 - (p.μh + p.η + p.q₂ + p.p₂) * x 7,
    p.p₁ * x 6 + (p.η + p.p₂) * x 7 - (p.μh + p.q₃ + p.δ) * x 8,
    p.q₁ * x 6 + p.q₂ * x 7 + p.q₃ * x 8 - p.μh * x 9]

/-- Disease-free state with both populations at their recruitment–mortality balance. -/
private noncomputable def Params.diseaseFree (p : Params) : Fin 10 → ℝ :=
  ![p.πv / p.μv, 0, 0, p.r * p.πh / p.μh, (1 - p.r) * p.πh / p.μh, 0, 0, 0, 0, 0]

/-- Spectral radius of `F V⁻¹`, with new-infection and net transfer matrices at the
disease-free state in the order `(Ev, Iv, Eh, Ah, Ih, Ph)`. -/
private noncomputable def Params.reproductionNumber (p : Params) : ℝ :=
  let a := p.β * p.αh * (p.πv / p.μv) / (p.πh / p.μh)
  let b := p.β * p.αv * (p.r + p.θ * (1 - p.r))
  let F : Matrix (Fin 6) (Fin 6) ℝ :=
    !![0, 0, 0, a * p.lam, a, 0;
       0, 0, 0, 0, 0, 0;
       0, b, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0]
  let V : Matrix (Fin 6) (Fin 6) ℝ :=
    !![p.γv + p.μv, 0, 0, 0, 0, 0;
       -p.γv, p.μv, 0, 0, 0, 0;
       0, 0, p.γh + p.μh, 0, 0, 0;
       0, 0, -p.ρ * p.γh, p.μh + p.q₁ + p.p₁, 0, 0;
       0, 0, -(1 - p.ρ) * p.γh, 0, p.μh + p.η + p.q₂ + p.p₂, 0;
       0, 0, 0, -p.p₁, -(p.η + p.p₂), p.μh + p.q₃ + p.δ]
  R0 F V

/-- The human infectious-period factor in transmission to mosquitoes, weighted by course
and relative infectiousness. -/
private noncomputable def Params.humanFactor (p : Params) : ℝ :=
  p.lam * p.ρ / (p.μh + p.q₁ + p.p₁) + (1 - p.ρ) / (p.μh + p.η + p.q₂ + p.p₂)

/-- **Reproduction number of a dengue model with active case finding.** Assume all parameters
are positive, `r, ρ, θ < 1` and the transmission probabilities `αv, αh ≤ 1`. The claimed
boundedness is that one bounded positively invariant region eventually contains every
forward solution from nonnegative counts with positive human population. Relative to solutions
in that state space, the disease-free equilibrium is locally asymptotically stable for
`R₀ < 1` and Lyapunov unstable for `R₀ > 1`.

The formula for the square of the next-generation spectral radius `R₀` is
`β² πv αv αh μh γv γh (r + θ (1-r)) / (μv² πh (γv+μv) (γh+μh))` times
`lam ρ / (μh+q₁+p₁) + (1-ρ) / (μh+η+q₂+p₂)`. Increasing any one of `p₁, p₂, η` strictly
reduces `R₀`; increasing `p₁` also strictly reduces this human-to-vector factor.

Source: [I. Ghosh, P. K. Tiwari and J. Chattopadhyay, *Effect of active case finding on dengue
control: Implications from a mathematical model* (arXiv:1808.08123, §2, Lemma 2.1, and §3,
next-generation calculation and Theorem 3.1) (not read; unverified)][ghosh2018dengue]. -/
theorem_wanted reproductionNumber_sq_and_diseaseFree_threshold (p : Params) (hp : p.Admissible) :
    (∃ Ω ⊆ feasible, Bornology.IsBounded Ω ∧
      ∀ x : ℝ → Fin 10 → ℝ, IsIntegralCurveOn x (fun _ => p.field) (Ici 0) → x 0 ∈ feasible →
        (x 0 ∈ Ω → ∀ t ≥ 0, x t ∈ Ω) ∧ ∀ᶠ t in atTop, x t ∈ Ω) ∧
    p.reproductionNumber ^ 2 =
      p.β ^ 2 * p.πv * p.αv * p.αh * p.μh * p.γv * p.γh * (p.r + p.θ * (1 - p.r)) /
        (p.μv ^ 2 * p.πh * (p.γv + p.μv) * (p.γh + p.μh)) * p.humanFactor ∧
    p.field p.diseaseFree = 0 ∧
    (p.reproductionNumber < 1 → LocallyAsymptoticallyStable p.field feasible p.diseaseFree) ∧
    (1 < p.reproductionNumber → Unstable p.field feasible p.diseaseFree) ∧
    StrictAntiOn (fun u => ({ p with p₁ := u }).reproductionNumber) (Ioi 0) ∧
    StrictAntiOn (fun u => ({ p with p₂ := u }).reproductionNumber) (Ioi 0) ∧
    StrictAntiOn (fun u => ({ p with η := u }).reproductionNumber) (Ioi 0) ∧
    StrictAntiOn (fun u => ({ p with p₁ := u }).humanFactor) (Ioi 0)

end WantedExt.Biology.Epidemiology.DengueActiveCaseFindingWanted
