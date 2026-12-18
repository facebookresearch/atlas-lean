/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.ImitationEnvironmentDynamics
public import Mathlib.Analysis.ODE.Basic

/-!
# Periodic orbits in imitation–environment coevolutionary dynamics

Theorem 2 and Corollaries 1 and 2 of Liu, Cao and Wu for the dynamics of
`Domains.Biology.Ecology.ImitationEnvironmentDynamics`,

  `ẋ = x (1 - x) (g(β (π_C - π_D)) - g(β (π_D - π_C)))`,  `ṅ = ε n (1 - n) (-1 + (1 + θ) x)`.

Liu, Cao and Wu treat the edges of the square `[0, 1]²` as a heteroclinic cycle through the four
corners, `(0, 0) → (1, 0) → (1, 1) → (0, 1) → (0, 0)`. With `Δ(u) = g(β u) - g(-β u)`, they show
from its characteristic matrix (Appendix B) that the cycle is repelling when
`Δ(S₀ - P₀) Δ(T₁ - R₁) > Δ(S₁ - P₁) Δ(T₀ - R₀)` and asymptotically stable when the reverse holds.
With their Theorem 1 and the Poincaré–Bendixson theorem they conclude (Appendices C–E) that
interior forward orbits accumulate on periodic orbits when the interior equilibrium is unstable and
the cycle repelling, and interior backward orbits do when the interior equilibrium is stable and
the cycle asymptotically stable. None of this is proved here.

## Implementation notes

* Liu, Cao and Wu's proof combines the local stability of the interior equilibrium
  (`Domains.Biology.Ecology.ImitationEnvironmentDynamics.Game.local_stability`), the stability of
  the heteroclinic cycle from the characteristic matrix of its saddles (their Appendix B) and the
  Poincaré–Bendixson theorem. The last is
  `MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics.poincare_bendixson`, on
  `EuclideanSpace ℝ (Fin 2)`. The stability of the heteroclinic cycle, and the exclusion of the
  interior equilibrium from limit sets of other orbits, are not formalized.
* The statement asserts periodic orbits and limit sets, not limit cycles. Liu, Cao and Wu call an
  isolated closed orbit a limit cycle (Definition 3); their proofs of Corollaries 1 and 2
  (Appendices D and E) find a periodic orbit in an annulus that orbits enter and do not leave, or
  leave and do not enter, and do not show that it is isolated.
* As in `local_stability`, the statement assumes `β > 0` and `g'(0) > 0`.
* Equation numbers are those printed in arXiv:2210.10552v1.

## References

* Y. Liu, L. Cao and B. Wu, "General non-linear imitation leads to limit cycles in
  eco-evolutionary dynamics", Chaos, Solitons & Fractals 165 (2022), 112817; numbering of
  arXiv:2210.10552v1, the version read: Section 3.2, Theorem 2, Definition 3, Corollaries 1 and 2
  and Eqs. (7)–(10); Appendices B–E.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.ImitationEnvironmentDynamicsWanted

open Domains.Biology.Ecology.ImitationEnvironmentDynamics

/-- **Periodic orbits in imitation–environment coevolutionary dynamics.** Let `G` be a game in
which cooperation dominates in the depleted environment and defection in the replete one,
`R₀ > T₀`, `S₀ > P₀`, `R₁ < T₁` and `S₁ < P₁`; let `g : ℝ → ℝ` be strictly increasing and
continuously differentiable with `g'(0) > 0`, and let `β, ε, θ > 0`. Write
`Δ(u) = g(β u) - g(β (-u))` and `Q = (0, 1)²`, and consider the dynamics `field G g β ε θ`.

1. If `(S₀ - P₀)/(R₀ - T₀) < (P₁ - S₁)/(T₁ - R₁)` and
   `Δ(S₁ - P₁) Δ(T₀ - R₀) < Δ(S₀ - P₀) Δ(T₁ - R₁)`, there is a nonconstant periodic solution
   with values in `Q`. Moreover, for every solution `γ` on `[0, ∞)` with `γ 0 ∈ Q` other than the
   interior equilibrium, the ω-limit set `⋂ s, closure (γ '' [s, ∞))` is the orbit of a
   nonconstant periodic solution with values in `Q`.
2. If `(P₁ - S₁)/(T₁ - R₁) < (S₀ - P₀)/(R₀ - T₀)` and
   `Δ(S₀ - P₀) Δ(T₁ - R₁) < Δ(S₁ - P₁) Δ(T₀ - R₀)`, there is a nonconstant periodic solution
   with values in `Q`. Moreover, for every solution `γ` on `(-∞, 0]` with `γ 0 ∈ Q` other than
   the interior equilibrium, the α-limit set `⋂ s, closure (γ '' (-∞, s])` is the orbit of a
   nonconstant periodic solution with values in `Q`.

Liu, Cao and Wu's version (Theorem 2 and Corollaries 1 and 2): for `g` with values in `[0, 1]`,
positive, strictly increasing and continuously differentiable, and `β ≥ 0`, the system has a
periodic orbit and a stable limit cycle under the conditions of 1, Eqs. (7) and (8), and an
unstable limit cycle under those of 2, Eqs. (9) and (10).

Source: Y. Liu, L. Cao and B. Wu, "General non-linear imitation leads to limit cycles in
eco-evolutionary dynamics", Chaos, Solitons & Fractals 165 (2022), 112817, numbering of
arXiv:2210.10552v1 (the version read): Section 3.2, Theorem 2, Corollaries 1 and 2 and
Eqs. (7)–(10), and Appendices B–E. -/
public theorem_wanted periodic_orbits {G : Game} (hG : G.IsDominanceReversal) {g : ℝ → ℝ}
    (hg : StrictMono g) (hgC : ContDiff ℝ 1 g) (hg0 : 0 < deriv g 0) {β ε θ : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (hθ : 0 < θ) :
    ((G.S₀ - G.P₀) / (G.R₀ - G.T₀) < (G.P₁ - G.S₁) / (G.T₁ - G.R₁) →
      (g (β * (G.S₁ - G.P₁)) - g (β * (G.P₁ - G.S₁))) *
          (g (β * (G.T₀ - G.R₀)) - g (β * (G.R₀ - G.T₀))) <
        (g (β * (G.S₀ - G.P₀)) - g (β * (G.P₀ - G.S₀))) *
          (g (β * (G.T₁ - G.R₁)) - g (β * (G.R₁ - G.T₁))) →
      (∃ T : ℝ, 0 < T ∧ ∃ p : ℝ → Fin 2 → ℝ, IsIntegralCurve p (fun _ => G.field g β ε θ) ∧
        (∀ t, p (t + T) = p t) ∧ G.field g β ε θ (p 0) ≠ 0 ∧
        ∀ t, p t ∈ Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1) ∧
      ∀ γ : ℝ → Fin 2 → ℝ, IsIntegralCurveOn γ (fun _ => G.field g β ε θ) (Set.Ici 0) →
        γ 0 ∈ (Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1) → γ 0 ≠ G.interiorEquilibrium θ →
        ∃ T : ℝ, 0 < T ∧ ∃ p : ℝ → Fin 2 → ℝ, IsIntegralCurve p (fun _ => G.field g β ε θ) ∧
          (∀ t, p (t + T) = p t) ∧ G.field g β ε θ (p 0) ≠ 0 ∧
          (∀ t, p t ∈ Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1) ∧
          (⋂ s : ℝ, closure (γ '' Set.Ici s)) = Set.range p) ∧
    ((G.P₁ - G.S₁) / (G.T₁ - G.R₁) < (G.S₀ - G.P₀) / (G.R₀ - G.T₀) →
      (g (β * (G.S₀ - G.P₀)) - g (β * (G.P₀ - G.S₀))) *
          (g (β * (G.T₁ - G.R₁)) - g (β * (G.R₁ - G.T₁))) <
        (g (β * (G.S₁ - G.P₁)) - g (β * (G.P₁ - G.S₁))) *
          (g (β * (G.T₀ - G.R₀)) - g (β * (G.R₀ - G.T₀))) →
      (∃ T : ℝ, 0 < T ∧ ∃ p : ℝ → Fin 2 → ℝ, IsIntegralCurve p (fun _ => G.field g β ε θ) ∧
        (∀ t, p (t + T) = p t) ∧ G.field g β ε θ (p 0) ≠ 0 ∧
        ∀ t, p t ∈ Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1) ∧
      ∀ γ : ℝ → Fin 2 → ℝ, IsIntegralCurveOn γ (fun _ => G.field g β ε θ) (Set.Iic 0) →
        γ 0 ∈ (Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1) → γ 0 ≠ G.interiorEquilibrium θ →
        ∃ T : ℝ, 0 < T ∧ ∃ p : ℝ → Fin 2 → ℝ, IsIntegralCurve p (fun _ => G.field g β ε θ) ∧
          (∀ t, p (t + T) = p t) ∧ G.field g β ε θ (p 0) ≠ 0 ∧
          (∀ t, p t ∈ Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1) ∧
          (⋂ s : ℝ, closure (γ '' Set.Iic s)) = Set.range p)

end WantedExt.Biology.Ecology.ImitationEnvironmentDynamicsWanted
