/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Domains.Biology.Epidemiology.NonlinearIncidenceGlobalStability
public import MathlibExt.Analysis.ODE.LaSalle

@[expose] public section

namespace WantedExt.Biology.Epidemiology.HepatitisBGeneralIncidenceWanted

open Filter Set
open Domains.Biology.Epidemiology.NonlinearIncidenceGlobalStability (GloballyStable slopeAtZero)
open MathlibExt.Analysis.ODE (IsForwardInvariant)
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)

/-- **Global threshold for the hepatitis B model with general incidence.** Let recruitment
`Λ`, natural and disease mortality `μ₀, μ₁`, recovery `β` and vaccination `ν` be positive.
Write `a = μ₀ + ν` and `b = μ₀ + μ₁ + β`. In susceptible, infected and recovered coordinates
`(S, I, R)` the equations are `S' = Λ - f(S,I) - a S`, `I' = f(S,I) - b I` and
`R' = β I + ν S - μ₀ R`.

On the closed nonnegative quadrant `f` is differentiable, vanishes on both axes, is positive
in the interior and satisfies `f(S,I) ≤ η S` for some `η > 0`. Its `S` partial is positive
and bounded for `S ≥ 0, I > 0`, and `∂ᵢ f ≥ 0` and `I ∂ᵢ f ≤ f` throughout the quadrant,
where `∂ᵢ` denotes the infected partial. Derivatives at the boundary are taken within the
domain. For the vector field outside it, evaluate `f` at the nonnegative parts of its inputs.

Every nonnegative state admits a global forward solution. All solutions starting there stay
nonnegative, and all global ones eventually satisfy a common norm bound. The only disease-free
equilibrium is `(S₀, 0, ν Λ / (μ₀ a))` with `S₀ = Λ / a`. The next-generation reproduction
number is `R₀ = ∂ᵢ f(S₀,0) / b`. If `R₀ ≤ 1`, this equilibrium is globally asymptotically stable.

A strictly positive equilibrium exists exactly when `R₀ > 1`. It is unique: writing
`s(i) = (Λ - b i) / a`, its infected coordinate `I` is the unique positive root of
`f(s(i),i) = b i` with `s(i) ≥ 0`, and `S = s(I)`, `R = (β I + ν S) / μ₀`. It is globally
asymptotically stable for `I(0) > 0`. In both cases stability means Lyapunov stability in the
nonnegative orthant and convergence of all forward solutions from the indicated initial states.

Source: [M. T. Hoang, *Dynamical analysis of a generalized hepatitis B epidemic model and its
dynamically consistent discrete model* (arXiv version, §2, Propositions 1–2 and
Theorems 1–3) (not read; unverified)][hoang2021hepatitis]. -/
theorem_wanted global_threshold (Λ μ₀ μ₁ β ν : ℝ) (f : ℝ × ℝ → ℝ)
    (hΛ : 0 < Λ) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hβ : 0 < β) (hν : 0 < ν)
    (hdiff : DifferentiableOn ℝ f (Ici 0))
    (haxes : ∀ x ≥ 0, f (x, 0) = 0 ∧ f (0, x) = 0)
    (hpos : ∀ s > 0, ∀ i > 0, 0 < f (s, i))
    (hbound : ∃ η > 0, ∀ s ≥ 0, ∀ i ≥ 0, f (s, i) ≤ η * s)
    (hS : ∃ M : ℝ, ∀ s ≥ 0, ∀ i > 0, derivWithin (fun u => f (u, i)) (Ici 0) s ∈ Ioc 0 M)
    (hI : ∀ s ≥ 0, ∀ i ≥ 0, 0 ≤ derivWithin (fun u => f (s, u)) (Ici 0) i)
    (hratio : ∀ s ≥ 0, ∀ i ≥ 0, i * derivWithin (fun u => f (s, u)) (Ici 0) i ≤ f (s, i)) :
    let a := μ₀ + ν
    let b := μ₀ + μ₁ + β
    let D := Ici (0 : ℝ × ℝ × ℝ)
    let F := fun x : ℝ × ℝ × ℝ =>
      let (s, i, r) := x
      let incidence := f (max s 0, max i 0)
      (Λ - incidence - a * s, incidence - b * i, β * i + ν * s - μ₀ * r)
    let E₀ := (Λ / a, (0 : ℝ), ν * Λ / (μ₀ * a))
    let c := slopeAtZero (fun i => f (Λ / a, i))
    let R₀ := R0 (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (b • 1)
    let endemic := fun e : ℝ × ℝ × ℝ => 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2 ∧ F e = 0
    let S := fun i => (Λ - b * i) / a
    IsForwardInvariant F D ∧
    (∀ T ≥ 0, ∀ x : ℝ → ℝ × ℝ × ℝ, IsIntegralCurveOn x (fun _ => F) (Icc 0 T) →
      x 0 ∈ D → x T ∈ D) ∧
    (∃ B > 0, ∀ x : ℝ → ℝ × ℝ × ℝ, IsIntegralCurveOn x (fun _ => F) (Ici 0) →
      x 0 ∈ D → ∀ᶠ t in atTop, ‖x t‖ ≤ B) ∧
    (∀ e, (e ∈ D ∧ e.2.1 = 0 ∧ F e = 0) ↔ e = E₀) ∧
    R₀ = c / b ∧
    (R₀ ≤ 1 → GloballyStable F D D E₀) ∧
    ((∃ e, endemic e) ↔ 1 < R₀) ∧
    ∀ e, endemic e → (∀ y, endemic y → y = e) ∧
      (∀ i, (0 < i ∧ 0 ≤ S i ∧ f (S i, i) = b * i) ↔ i = e.2.1) ∧
      e.1 = S e.2.1 ∧ e.2.2 = (β * e.2.1 + ν * e.1) / μ₀ ∧
      GloballyStable F D {x ∈ D | 0 < x.2.1} e

end WantedExt.Biology.Epidemiology.HepatitisBGeneralIncidenceWanted
