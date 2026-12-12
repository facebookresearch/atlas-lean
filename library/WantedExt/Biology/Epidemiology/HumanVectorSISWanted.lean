/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr

/-!
# Global threshold dynamics and optimal control of the human-vector SIS model

The human-vector SIS (HV-SIS) model of Zino, Casu and Rizzo couples an SIS model for humans
with a contagion model and a birth–death process for vectors. With `x ∈ [0, 1]` the fraction of
infected humans, `y ≥ 0` the quantity of non-carrier vectors and `z ≥ 0` the quantity of carrier
vectors, it reads

  `ẋ = -γ x + β_h (1 - x) z`, `ẏ = ω - μ y - β_v x y`, `ż = β_v x y - μ z`.

`global_threshold_and_optimal_control` states the forward invariance of the two halves of the
domain, the equilibria, the threshold dichotomy at `σ₀ = β_h β_v ω / (γ μ²)`, the same dichotomy
for the model with vector control and personal protection, and the cheapest constant controls
that guarantee eradication.

Sources: L. Zino, A. Casu and A. Rizzo, "A Human-Vector Susceptible–Infected–Susceptible Model
for Analyzing and Controlling the Spread of Vector-Borne Diseases", 2025 European Control
Conference (ECC), 1219–1224, https://doi.org/10.23919/ecc65951.2025.11186881; locators refer to
the arXiv version, arXiv:2510.14787v2, Eq. (2), Lemma 1, Proposition 1, Theorem 1, Corollary 1,
Theorem 2 and Corollary 2.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.HumanVectorSISWanted

open Filter Topology

noncomputable section

/-- A state `(x, y, z)` of the HV-SIS model: the fraction `x` of infected humans, the quantity
`y` of non-carrier vectors and the quantity `z` of carrier vectors. -/
abbrev State := ℝ × ℝ × ℝ

/-- The domain `𝒟 = {(x, y, z) : 0 ≤ x ≤ 1, y ≥ 0, z ≥ 0}` of the HV-SIS model. -/
def domain : Set State :=
  Set.Icc 0 1 ×ˢ (Set.Ici 0 ×ˢ Set.Ici 0)

/-- Parameters of the HV-SIS model: the human recovery rate `γ` (`gamma`), the human contagion
rate `β_h` (`betaH`), the vector contagion rate `β_v` (`betaV`), the vector birth rate `ω`
(`omega`) and the vector death rate `μ` (`mu`). -/
structure Params where
  /-- Human recovery rate `γ`. -/
  gamma : ℝ
  /-- Human contagion rate `β_h`. -/
  betaH : ℝ
  /-- Vector contagion rate `β_v`. -/
  betaV : ℝ
  /-- Vector birth rate `ω`. -/
  omega : ℝ
  /-- Vector death rate `μ`. -/
  mu : ℝ

namespace Params

/-- All five rates `γ, β_h, β_v, ω, μ` are strictly positive. -/
def Positive (P : Params) : Prop :=
  0 < P.gamma ∧ 0 < P.betaH ∧ 0 < P.betaV ∧ 0 < P.omega ∧ 0 < P.mu

/-- The right-hand side of the HV-SIS model at `s = (x, y, z)`:
`(-γ x + β_h (1 - x) z, ω - μ y - β_v x y, β_v x y - μ z)`. -/
def field (P : Params) (s : State) : State :=
  (-P.gamma * s.1 + P.betaH * (1 - s.1) * s.2.2,
    P.omega - P.mu * s.2.1 - P.betaV * s.1 * s.2.1,
    P.betaV * s.1 * s.2.1 - P.mu * s.2.2)

/-- `s` is a trajectory of the HV-SIS model on `[0, ∞)`: at every `t ≥ 0` it has derivative
`field P (s t)` within `[0, ∞)`, which is one-sided at `t = 0`. -/
def IsSolution (P : Params) (s : ℝ → State) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt s (P.field (s t)) (Set.Ici 0) t

/-- A set `A` of states is forward invariant: every trajectory `s` of the model with
`s 0 ∈ A` has `s t ∈ A` for every `t ≥ 0`. -/
def IsForwardInvariant (P : Params) (A : Set State) : Prop :=
  ∀ s : ℝ → State, P.IsSolution s → s 0 ∈ A → ∀ t, 0 ≤ t → s t ∈ A

/-- The epidemic threshold `σ₀ = β_h β_v ω / (γ μ²)`. -/
def threshold (P : Params) : ℝ :=
  P.betaH * P.betaV * P.omega / (P.gamma * P.mu ^ 2)

/-- The candidate disease-free point `(0, ω / μ, 0)`, an equilibrium when the rates are positive. -/
def diseaseFree (P : Params) : State :=
  (0, P.omega / P.mu, 0)

/-- The candidate second equilibrium `(x̄, ȳ, z̄)`, endemic for positive rates with threshold
greater than one, with `x̄ = (ω β_h β_v - μ² γ) / (ω β_h β_v + μ γ β_v)`,
`ȳ = (γ μ + β_h ω) / (β_h (β_v + μ))` and `z̄ = (ω β_h β_v - μ² γ) / (μ β_h β_v + μ² β_h)`. -/
def endemic (P : Params) : State :=
  ((P.omega * P.betaH * P.betaV - P.mu ^ 2 * P.gamma) /
      (P.omega * P.betaH * P.betaV + P.mu * P.gamma * P.betaV),
    (P.gamma * P.mu + P.betaH * P.omega) / (P.betaH * (P.betaV + P.mu)),
    (P.omega * P.betaH * P.betaV - P.mu ^ 2 * P.gamma) /
      (P.mu * P.betaH * P.betaV + P.mu ^ 2 * P.betaH))

/-- The parameters of the model under the controls `u = (u₁, u₂)`: vector control raises the
vector death rate to `μ + u₁` and personal protection lowers the human contagion rate to
`β_h - u₂`; the other rates are unchanged. -/
def controlled (P : Params) (u : ℝ × ℝ) : Params :=
  { P with mu := P.mu + u.1, betaH := P.betaH - u.2 }

/-- The admissible controls `u = (u₁, u₂)` with `u₁ ≥ 0` and `0 ≤ u₂ ≤ β_h`. -/
def controlSet (P : Params) : Set (ℝ × ℝ) :=
  Set.Ici 0 ×ˢ Set.Icc 0 P.betaH

/-- The admissible controls that meet the threshold criterion: those whose controlled threshold
`σ_c = (β_h - u₂) β_v ω / (γ (μ + u₁)²)` is at most `1`. For positive rates
`global_threshold_and_optimal_control` states that this implies eradication. -/
def eradicatingControls (P : Params) : Set (ℝ × ℝ) :=
  {u | u ∈ P.controlSet ∧ (P.controlled u).threshold ≤ 1}

/-- `u` is a cheapest control meeting the threshold criterion for the cost `C`: `u` lies in
`eradicatingControls P` and `C u ≤ C v` for every `v` there. -/
def IsCheapestEradicating (P : Params) (C : ℝ × ℝ → ℝ) (u : ℝ × ℝ) : Prop :=
  u ∈ P.eradicatingControls ∧ IsMinOn C P.eradicatingControls u

/-- The set `𝒞` of cost weights `(c₁, c₂)` with `c₁ / c₂ > 2 γ μ / (β_v ω)` and
`(c₁ / c₂ · β_v ω - γ μ)² ≥ β_h β_v γ ω`. -/
def protectionRegion (P : Params) : Set (ℝ × ℝ) :=
  {c | 2 * P.gamma * P.mu / (P.betaV * P.omega) < c.1 / c.2 ∧
    P.betaH * P.betaV * P.gamma * P.omega ≤
      (c.1 / c.2 * P.betaV * P.omega - P.gamma * P.mu) ^ 2}

end Params

open Params

/-- **Global threshold dynamics and optimal control of the human-vector SIS model.** Let the
human recovery rate `γ`, the human contagion rate `β_h`, the vector contagion rate `β_v`, the
vector birth rate `ω` and the vector death rate `μ` be positive, and consider trajectories
`(x, y, z)` on `[0, ∞)` of `ẋ = -γ x + β_h (1 - x) z`, `ẏ = ω - μ y - β_v x y`,
`ż = β_v x y - μ z` starting in `𝒟 = {0 ≤ x ≤ 1, y ≥ 0, z ≥ 0}`. Let
`σ₀ = β_h β_v ω / (γ μ²)`. Then:

1. (Invariance) The sets `𝒟 ∩ {y + z ≤ ω / μ}` and `𝒟 ∩ {y + z ≥ ω / μ}` are forward
   invariant.
2. (Equilibria) The disease-free point `(0, ω / μ, 0)` lies in `𝒟` and is an equilibrium. The
   endemic point `(x̄, ȳ, z̄)` with `x̄ = (ω β_h β_v - μ² γ) / (ω β_h β_v + μ γ β_v)`,
   `ȳ = (γ μ + β_h ω) / (β_h (β_v + μ))` and `z̄ = (ω β_h β_v - μ² γ) / (μ β_h β_v + μ² β_h)` lies
   in `𝒟`, is an equilibrium and differs from the disease-free point if and only if `σ₀ > 1`.
   Every equilibrium in `𝒟` is one of these two points.
3. (Global dynamics) If `σ₀ ≤ 1`, every trajectory tends to `(0, ω / μ, 0)`. If `σ₀ > 1`,
   every trajectory with `x(0) ≠ 0` or `z(0) ≠ 0` tends to `(x̄, ȳ, z̄)`.
4. (Controlled dichotomy) For controls `u₁ ≥ 0` and `0 ≤ u₂ ≤ β_h`, replace `μ` by `μ + u₁`
   and `β_h` by `β_h - u₂`, with controlled threshold `σ_c = (β_h - u₂) β_v ω / (γ (μ + u₁)²)`.
   If `σ_c ≤ 1`, every trajectory of the controlled model starting in `𝒟` tends to
   `(0, ω / (μ + u₁), 0)`. If `σ_c > 1`, every trajectory of the controlled model starting in
   `𝒟` with `x(0) ≠ 0` or `z(0) ≠ 0` tends to the endemic point of the controlled rates, given
   by the formulas of item 2 with `μ + u₁` for `μ` and `β_h - u₂` for `β_h`.
5. (Optimal control) Let `C` be differentiable on the control set `[0, ∞) × [0, β_h]` and
   strictly increasing there in `u₁` for each fixed `u₂` and in `u₂` for each fixed `u₁`. Call
   a control cheapest if it minimizes `C` over the controls in that set with `σ_c ≤ 1`. If
   `σ₀ ≤ 1`, `(0, 0)` is the only cheapest control. If `σ₀ > 1`, every cheapest control
   `(u₁, u₂)` has `σ_c = 1` and `u₂ < β_h`, and there are `λ ≥ 0`, `ν₁ ≥ 0`, `ν₂ ≥ 0` with
   `∂₁C - 2 λ γ (μ + u₁) - ν₁ = 0`, `∂₂C - λ β_v ω - ν₂ = 0`,
   `(β_h - u₂) β_v ω = γ (μ + u₁)²` and `ν₁ u₁ = ν₂ u₂ = 0`, where `∂₁C` and `∂₂C` are the
   partial derivatives of `C` at `(u₁, u₂)` within the control set (one-sided on its
   boundary). In particular `ν₁ = ν₂ = 0` when `u₁ > 0` and `u₂ > 0`.
6. (Linear cost) For `C(u₁, u₂) = c₁ u₁ + c₂ u₂` with `c₁ > 0`, `c₂ > 0` and `σ₀ > 1`, let `𝒞`
   be the set of `(c₁, c₂)` with `c₁ / c₂ > 2 γ μ / (β_v ω)` and
   `(c₁ / c₂ · β_v ω - γ μ)² ≥ β_h β_v γ ω`. If `(c₁, c₂) ∉ 𝒞`, the control
   `(√(β_h β_v ω / γ) - μ, 0)` is the only cheapest control. If `(c₁, c₂) ∈ 𝒞`, the control
   `(0, (β_h β_v ω - γ μ²) / (β_v ω))` is cheapest; the statement does not assert that it is the
   only one. Every cheapest control has `u₁ = 0` or `u₂ = 0`.

Source: L. Zino, A. Casu and A. Rizzo, ECC 2025, https://doi.org/10.23919/ecc65951.2025.11186881,
arXiv:2510.14787v2: Lemma 1 (item 1), Proposition 1 (item 2), Theorem 1 (item 3), Corollary 1
(item 4), Theorem 2 (item 5) and Corollary 2 (item 6). Theorem 2 of the source states, for every
`σ₀` and under its Assumption 1 (`C` nonnegative and monotonically increasing), that the optimum
solves `∂₁C - 2 λ γ (μ + u₁) = 0`, `∂₂C - λ β_v ω = 0`, `(β_h - u₂) β_v ω - γ (μ + u₁)² = 0`
(its (16)). Item 5 asks `C` to be strictly increasing, as the source's proof uses, and not to be
nonnegative. The source does not prove the multipliers `ν₁` and `ν₂`, the bound `u₂ < β_h`, or
that `(0, 0)` is the only cheapest control when `σ₀ ≤ 1`; it derives item 6 from (16). -/
theorem_wanted global_threshold_and_optimal_control (P : Params) (hP : P.Positive) :
    -- Item 1: invariance of the two halves of the domain.
    P.IsForwardInvariant (domain ∩ {s | s.2.1 + s.2.2 ≤ P.omega / P.mu}) ∧
    P.IsForwardInvariant (domain ∩ {s | P.omega / P.mu ≤ s.2.1 + s.2.2}) ∧
    -- Item 2: the equilibria.
    (P.diseaseFree ∈ domain ∧ P.field P.diseaseFree = 0) ∧
    (P.endemic ∈ domain ∧ P.field P.endemic = 0 ∧ P.endemic ≠ P.diseaseFree ↔
      1 < P.threshold) ∧
    (∀ e ∈ domain, P.field e = 0 → e = P.diseaseFree ∨ e = P.endemic) ∧
    -- Item 3: the global dynamics.
    (P.threshold ≤ 1 → ∀ s : ℝ → State, P.IsSolution s → s 0 ∈ domain →
      Tendsto s atTop (𝓝 P.diseaseFree)) ∧
    (1 < P.threshold → ∀ s : ℝ → State, P.IsSolution s → s 0 ∈ domain →
      ((s 0).1 ≠ 0 ∨ (s 0).2.2 ≠ 0) → Tendsto s atTop (𝓝 P.endemic)) ∧
    -- Item 4: the same dichotomy for the controlled model.
    (∀ u ∈ P.controlSet, (P.controlled u).threshold ≤ 1 →
      ∀ s : ℝ → State, (P.controlled u).IsSolution s → s 0 ∈ domain →
        Tendsto s atTop (𝓝 (P.controlled u).diseaseFree)) ∧
    (∀ u ∈ P.controlSet, 1 < (P.controlled u).threshold →
      ∀ s : ℝ → State, (P.controlled u).IsSolution s → s 0 ∈ domain →
        ((s 0).1 ≠ 0 ∨ (s 0).2.2 ≠ 0) → Tendsto s atTop (𝓝 (P.controlled u).endemic)) ∧
    -- Item 5: cheapest eradicating controls for a strictly increasing differentiable cost.
    (∀ C : ℝ × ℝ → ℝ, DifferentiableOn ℝ C P.controlSet →
      (∀ u₂ ∈ Set.Icc 0 P.betaH, StrictMonoOn (fun u₁ => C (u₁, u₂)) (Set.Ici 0)) →
      (∀ u₁ ∈ Set.Ici (0 : ℝ), StrictMonoOn (fun u₂ => C (u₁, u₂)) (Set.Icc 0 P.betaH)) →
      (P.threshold ≤ 1 →
        P.IsCheapestEradicating C (0, 0) ∧ ∀ u, P.IsCheapestEradicating C u → u = (0, 0)) ∧
      (1 < P.threshold → ∀ u, P.IsCheapestEradicating C u →
        (P.controlled u).threshold = 1 ∧ u.2 < P.betaH ∧
        ∃ lam ν₁ ν₂ : ℝ, 0 ≤ lam ∧ 0 ≤ ν₁ ∧ 0 ≤ ν₂ ∧
          fderivWithin ℝ C P.controlSet u (1, 0) -
              2 * lam * P.gamma * (P.mu + u.1) - ν₁ = 0 ∧
          fderivWithin ℝ C P.controlSet u (0, 1) - lam * P.betaV * P.omega - ν₂ = 0 ∧
          (P.betaH - u.2) * P.betaV * P.omega = P.gamma * (P.mu + u.1) ^ 2 ∧
          ν₁ * u.1 = 0 ∧ ν₂ * u.2 = 0)) ∧
    -- Item 6: the linear cost.
    (∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ → 1 < P.threshold →
      ((c₁, c₂) ∉ P.protectionRegion →
        P.IsCheapestEradicating (fun u => c₁ * u.1 + c₂ * u.2)
          (√(P.betaH * P.betaV * P.omega / P.gamma) - P.mu, 0) ∧
        ∀ u, P.IsCheapestEradicating (fun u => c₁ * u.1 + c₂ * u.2) u →
          u = (√(P.betaH * P.betaV * P.omega / P.gamma) - P.mu, 0)) ∧
      ((c₁, c₂) ∈ P.protectionRegion →
        P.IsCheapestEradicating (fun u => c₁ * u.1 + c₂ * u.2)
          (0, (P.betaH * P.betaV * P.omega - P.gamma * P.mu ^ 2) / (P.betaV * P.omega))) ∧
      ∀ u, P.IsCheapestEradicating (fun u => c₁ * u.1 + c₂ * u.2) u → u.1 = 0 ∨ u.2 = 0)

end

end WantedExt.Biology.Epidemiology.HumanVectorSISWanted
