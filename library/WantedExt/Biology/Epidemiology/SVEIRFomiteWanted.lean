/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SVEIRFomite

/-!
# SVEIR model with saturating fomite transmission: invariant region and threshold

Wanted statements for the SVEIR model with a Hill-type environmental dose response, whose
equations, solutions, disease-free state, control reproduction number and next-generation
matrices are in `Domains.Biology.Epidemiology.SVEIRFomite`.

States are written in the coordinate order `(E, I, C, S, V)` of `SVEIRFomite.diseaseFreeState`,
as functions `Fin 3 ⊕ Fin 2 → ℝ` with the supremum norm. Solutions are the solutions of
`SVEIRFomite.IsSolution`: functions `S, E, I, V, C : ℝ → ℝ` that have a two-sided derivative at
every `t ≥ 0` equal to the right-hand side of the system. As in the source, the standing
assumptions on the parameters are collected in `Admissible`.

## Main statements

* `invariantRegion`: the region `Ω` is positively invariant and globally attracting, and the
  system is point dissipative on `Ω`.
* `diseaseFree_threshold`: the disease-free equilibrium, the formulas for the reproduction
  numbers, and the local stability of the disease-free equilibrium for `Rc < 1` and its
  instability for `Rc > 1`.

## References

* E. Penitente, U. Foryś and B. Gürbüz, *Global stability and uniform persistence in an epidemic
  model with saturating fomite-mediated transmission*, Ricerche di Matematica (2026), §2,
  Eqs. (1)–(3), Proposition 1, §3.1, Eqs. (4)–(7), and Propositions 2–3.
  <https://doi.org/10.1007/s11587-026-01159-9> (preprint arXiv:2603.28285).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SVEIRFomiteWanted

open Filter Topology
open Domains.Biology.Epidemiology.SVEIRFomite
open MathlibExt.Biology.Epidemiology

/-- A state `(E, I, C, S, V)` of the reduced SVEIR system. -/
abbrev State := Fin 3 ⊕ Fin 2 → ℝ

/-- The standing assumptions of the source: the Hill exponent is a positive natural number, all
other parameters are positive, `p < 1`, and vaccinated hosts are less susceptible,
`β₂ ≤ β₁` and `α₂ ≤ α₁`. -/
structure Admissible (P : Parameters) : Prop where
  n_pos : 0 < P.n
  κ_pos : 0 < P.κ
  Λ_pos : 0 < P.Λ
  μ_pos : 0 < P.μ
  σ_pos : 0 < P.σ
  η_pos : 0 < P.η
  p_pos : 0 < P.p
  p_lt_one : P.p < 1
  β₁_pos : 0 < P.β₁
  β₂_pos : 0 < P.β₂
  α₁_pos : 0 < P.α₁
  α₂_pos : 0 < P.α₂
  ξ_pos : 0 < P.ξ
  γ_pos : 0 < P.γ
  d_pos : 0 < P.d
  φ_pos : 0 < P.φ
  ω_pos : 0 < P.ω
  β₂_le : P.β₂ ≤ P.β₁
  α₂_le : P.α₂ ≤ P.α₁

/-- The state `(E, I, C, S, V)` at time `t` of the functions `S, E, I, V, C`. -/
def stateAt (S E I V C : ℝ → ℝ) (t : ℝ) : State :=
  Sum.elim ![E t, I t, C t] ![S t, V t]

/-- The nonnegative cone `ℝ⁵₊`, the set of admissible initial states. -/
def nonnegCone : Set State := {x | ∀ j, 0 ≤ x j}

/-- The region `Ω = {(S, E, I, V, C) ∈ ℝ⁵₊ : S > 0, S + E + I + V ≤ Λ / μ, C ≤ φ Λ / (ω μ)}`,
in the coordinate order `(E, I, C, S, V)`. -/
def Omega (P : Parameters) : Set State :=
  {x | x ∈ nonnegCone ∧ 0 < x (.inr 0) ∧
    x (.inr 0) + x (.inl 0) + x (.inl 1) + x (.inr 1) ≤ P.Λ / P.μ ∧
    x (.inl 2) ≤ P.φ * P.Λ / (P.ω * P.μ)}

/-- **Invariant region of the SVEIR fomite model.** Here a solution is a solution in the sense of
`SVEIRFomite.IsSolution`, defined and differentiable for all `t ≥ 0`, and `Omega P` is the region
`Ω` of the source: the states `(S, E, I, V, C) ∈ ℝ⁵₊` with `S > 0`, `S + E + I + V ≤ Λ / μ` and
`C ≤ φ Λ / (ω μ)`. For parameters satisfying the standing assumptions of the source (`Admissible`)
the statement has four parts. Every initial state in `ℝ⁵₊` is the initial state of a solution.
The region `Ω` is positively invariant: a solution that starts in `Ω` stays in `Ω` for all
`t ≥ 0`. It is globally attracting: the distance from the state to `Ω` of every solution starting
in `ℝ⁵₊` tends to `0`. The system is point dissipative on `Ω`: there is a compact set `K ⊆ Ω`
such that every solution starting in `Ω` lies, from some time on, in the interior of `K` relative
to `ℝ⁵₊`, that is, `K` is a neighbourhood of the state within `ℝ⁵₊`.

Source: E. Penitente, U. Foryś and B. Gürbüz, "Global stability and uniform persistence in an
epidemic model with saturating fomite-mediated transmission", Ricerche di Matematica (2026),
Section 2 (model and dose-response function), Proposition 1 (proved in Appendix A) and
Proposition 3. https://doi.org/10.1007/s11587-026-01159-9 -/
theorem_wanted invariantRegion (P : Parameters) (hP : Admissible P) :
    (∀ x₀ ∈ nonnegCone, ∃ S E I V C : ℝ → ℝ, IsSolution P S E I V C ∧
      stateAt S E I V C 0 = x₀) ∧
    (∀ S E I V C : ℝ → ℝ, IsSolution P S E I V C →
      stateAt S E I V C 0 ∈ Omega P → ∀ t, 0 ≤ t → stateAt S E I V C t ∈ Omega P) ∧
    (∀ S E I V C : ℝ → ℝ, IsSolution P S E I V C →
      stateAt S E I V C 0 ∈ nonnegCone →
      Tendsto (fun t => Metric.infDist (stateAt S E I V C t) (Omega P)) atTop (𝓝 0)) ∧
    (∃ K : Set State, K ⊆ Omega P ∧ IsCompact K ∧
      ∀ S E I V C : ℝ → ℝ, IsSolution P S E I V C →
        stateAt S E I V C 0 ∈ Omega P →
        ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → K ∈ 𝓝[nonnegCone] (stateAt S E I V C t))

/-- **Disease-free equilibrium, reproduction numbers and local stability of the SVEIR fomite
model.** Here a solution is a solution in the sense of `SVEIRFomite.IsSolution`, defined and
differentiable for all `t ≥ 0`, and the parameters satisfy the standing assumptions of the source
(`Admissible`). Then:

* the constant solutions with `E = I = C = 0` are exactly those with `S = S₀` and `V = V₀`, where
  `S₀ = Λ (μ + η) / (μ (μ + η) + σ (μ + p η))` and
  `V₀ = Λ σ / (μ (μ + η) + σ (μ + p η))`, so the disease-free equilibrium is unique;
* the control reproduction number is `Rc = Rcᵈⁱʳ + δ₁ₙ Rcᵉⁿᵛ`, with
  `Rcᵈⁱʳ = ξ (β₁ S₀ + β₂ V₀) / ((ξ + μ) (μ + γ + d))` and
  `Rcᵉⁿᵛ = ξ φ (α₁ S₀ + α₂ V₀) / (κ ω (ξ + μ) (μ + γ + d))`, and the environmental term occurs
  only for `n = 1`;
* `Rc` is the next-generation spectral radius of the infected subsystem `(E, I, C)` at the
  disease-free equilibrium;
* without vaccination (`σ = 0`),
  `R₀ = ξ Λ / (μ (ξ + μ) (γ + d + μ)) * (β₁ + δ₁ₙ α₁ φ / (κ ω))`;
* if `Rc < 1`, the disease-free equilibrium is locally asymptotically stable: some `δ > 0` makes
  every state within `δ` of it the initial state of a solution, every `ε > 0` has a `δ > 0` such
  that each solution starting within `δ` of it stays within `ε` for all `t ≥ 0`, and some `δ > 0`
  makes every solution starting within `δ` of it converge to it;
* if `Rc > 1`, it is unstable: some `ε > 0` is such that every `δ > 0` admits a solution that
  starts within `δ` of it and reaches distance at least `ε` from it at some time `t ≥ 0`.

Distances are measured in the supremum norm on the coordinates `(E, I, C, S, V)`. Here
`δ₁ₙ` is `1` for `n = 1` and `0` otherwise. No conclusion is asserted at `Rc = 1`.

Source: E. Penitente, U. Foryś and B. Gürbüz, "Global stability and uniform persistence in an
epidemic model with saturating fomite-mediated transmission", Ricerche di Matematica (2026),
Section 3.1 (the disease-free equilibrium, `Rc`, `Rcᵈⁱʳ`, `Rcᵉⁿᵛ` and `R₀`) and Proposition 2.
https://doi.org/10.1007/s11587-026-01159-9 -/
theorem_wanted diseaseFree_threshold (P : Parameters) (hP : Admissible P) :
    S₀ P = P.Λ * (P.μ + P.η) / (P.μ * (P.μ + P.η) + P.σ * (P.μ + P.p * P.η)) ∧
    V₀ P = P.Λ * P.σ / (P.μ * (P.μ + P.η) + P.σ * (P.μ + P.p * P.η)) ∧
    (∀ s v : ℝ, IsSolution P (fun _ => s) (fun _ => 0) (fun _ => 0) (fun _ => v) (fun _ => 0) ↔
      s = S₀ P ∧ v = V₀ P) ∧
    Rc P =
      P.ξ * (P.β₁ * S₀ P + P.β₂ * V₀ P) / ((P.ξ + P.μ) * (P.μ + P.γ + P.d)) +
        (if P.n = 1 then
          P.ξ * P.φ * (P.α₁ * S₀ P + P.α₂ * V₀ P) /
            (P.κ * P.ω * (P.ξ + P.μ) * (P.μ + P.γ + P.d))
        else 0) ∧
    Rc P = NextGenerationMatrix.R0 (newInfectionMatrix P) (transitionMatrix P) ∧
    Rc { P with σ := 0 } =
      P.ξ * P.Λ / (P.μ * (P.ξ + P.μ) * (P.γ + P.d + P.μ)) *
        (P.β₁ + if P.n = 1 then P.α₁ * P.φ / (P.κ * P.ω) else 0) ∧
    (Rc P < 1 →
      (∃ δ > 0, ∀ x₀ : State, ‖x₀ - diseaseFreeState P‖ < δ →
        ∃ S E I V C : ℝ → ℝ, IsSolution P S E I V C ∧ stateAt S E I V C 0 = x₀) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ S E I V C : ℝ → ℝ, IsSolution P S E I V C →
        ‖stateAt S E I V C 0 - diseaseFreeState P‖ < δ →
        ∀ t, 0 ≤ t → ‖stateAt S E I V C t - diseaseFreeState P‖ < ε) ∧
      (∃ δ > 0, ∀ S E I V C : ℝ → ℝ, IsSolution P S E I V C →
        ‖stateAt S E I V C 0 - diseaseFreeState P‖ < δ →
        Tendsto (fun t => stateAt S E I V C t) atTop (𝓝 (diseaseFreeState P)))) ∧
    (1 < Rc P →
      ∃ ε > 0, ∀ δ > 0, ∃ S E I V C : ℝ → ℝ, IsSolution P S E I V C ∧
        ‖stateAt S E I V C 0 - diseaseFreeState P‖ < δ ∧
        ∃ t, 0 ≤ t ∧ ε ≤ ‖stateAt S E I V C t - diseaseFreeState P‖)

end WantedExt.Biology.Epidemiology.SVEIRFomiteWanted
