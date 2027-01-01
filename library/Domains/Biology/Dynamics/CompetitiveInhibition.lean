/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MichaelisMenten
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Tactic.Ring

/-!
# The mass-action system of competitive inhibition

The six species and five reactions define the competitive-inhibition network, and
`rateConstants` assigns the rate constants of its mass-action system.
For any real rate constants `k₁, k₋₁, k₂, k₃, k₋₃`, its mass-action field agrees with the six
rate equations. The proof expands the finite reaction sum and species products and
normalizes the resulting polynomial identities.

The enzyme mechanism `E + S ⇌ ES → E + P`, `E + I ⇌ EI`, in which substrate and inhibitor
bind only the free enzyme and never together, with mass-action kinetics. The six species are
`S, I, E, ES, EI, P` (substrate, inhibitor, free enzyme, enzyme–substrate complex, dead-end
enzyme–inhibitor complex, product) with concentrations `s, i, e, c, y, p`; here `i` is the
free inhibitor and `i + y` the total inhibitor. The five reactions are

  `E + S → ES` (`k₁`), `ES → E + S` (`k₋₁`), `ES → E + P` (`k₂`),
  `E + I → EI` (`k₃`), `EI → E + I` (`k₋₃`),

with real rate constants `k₁, k₋₁, k₂, k₃, k₋₃` (`kb`, `kb₃` in Lean; positive in the biological
setting). Its mass-action vector field
gives the system

  `s' = -k₁ e s + k₋₁ c`, `i' = -k₃ e i + k₋₃ y`, `p' = k₂ c`,
  `c' = k₁ e s - (k₋₁ + k₂) c`, `y' = k₃ e i - k₋₃ y`, `e' = -c' - y'`.

Functions `s, i, e, c, y, p : ℝ → ℝ` solve the mechanism on `[0, ∞)` when they are
differentiable at every `t ≥ 0` with these derivatives (`IsSolution`). The constants of the
mechanism are the Michaelis constant `K_M = (k₋₁ + k₂)/k₁` (`michaelisConstant`), the
substrate dissociation constant `K_S = k₋₁/k₁` (`substrateDissociation`) and the
enzyme–inhibitor dissociation constant `K_I = k₋₃/k₃` (the mixed-inhibition module's `dissocEI`).

The network, its mass-action field and the Michaelis constant are the shared definitions of
`MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork` and
`MathlibExt.Biology.Dynamics.MichaelisMenten`; the substrate and complex rates are the shared
`substrateRate` and `complexRate`; the free inhibitor obeys the same binding law as the
substrate, so its rate is `substrateRate` with `k₃`, `k₋₃`. The theorem
`isSolution_zero_inhibitor_iff` shows that with globally constant `i ≡ y ≡ 0`, the inhibitor
rates vanish and the remaining conditions are exactly those of the Michaelis–Menten system
with `kb = k₋₁`.

Sources: J. Eilertsen, S. Schnell and S. Walcher, "Natural parameter conditions for singular
perturbations of chemical and biochemical reaction networks", Bull. Math. Biol. 85 (2023),
article 48, https://doi.org/10.1007/s11538-023-01150-7; Section 6.3, Eqs. (74) and (75) of
arXiv:2211.10836v2 (2023), https://arxiv.org/abs/2211.10836v2 (the irreversible competitive
inhibition mechanism, its mass-action system with conservation laws, and the standard initial
data).
-/

@[expose] public section

namespace WantedExt.Biology.CompetitiveInhibitionWanted

open MathlibExt.Biology.Dynamics.MichaelisMenten
open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- **Species of the competitive-inhibition mechanism.** The six species: substrate, inhibitor, free
enzyme, enzyme–substrate complex, enzyme–inhibitor complex, product. -/
inductive Species : Type
  | S | I | E | ES | EI | P
  deriving DecidableEq

instance : Fintype Species where
  elems := {.S, .I, .E, .ES, .EI, .P}
  complete := fun x => by cases x <;> simp

/-- **Reactions of the competitive-inhibition mechanism.** The five reactions: substrate binding,
substrate unbinding, catalysis, inhibitor binding, inhibitor unbinding. -/
inductive Reaction : Type
  | bindS | unbindS | catalysis | bindI | unbindI
  deriving DecidableEq

instance : Fintype Reaction where
  elems := {.bindS, .unbindS, .catalysis, .bindI, .unbindI}
  complete := fun x => by cases x <;> simp

/-- The competitive-inhibition reaction network `E + S ⇌ ES → E + P`, `E + I ⇌ EI`:
substrate and inhibitor bind only the free enzyme and never together. -/
def competitiveInhibition : ReactionNetwork Species Reaction where
  src := fun r s => match r, s with
    | .bindS, .S => 1
    | .bindS, .E => 1
    | .unbindS, .ES => 1
    | .catalysis, .ES => 1
    | .bindI, .E => 1
    | .bindI, .I => 1
    | .unbindI, .EI => 1
    | _, _ => 0
  prod := fun r s => match r, s with
    | .bindS, .ES => 1
    | .unbindS, .S => 1
    | .unbindS, .E => 1
    | .catalysis, .E => 1
    | .catalysis, .P => 1
    | .bindI, .EI => 1
    | .unbindI, .E => 1
    | .unbindI, .I => 1
    | _, _ => 0

/-- The rate constants of the five reactions: `k₁` for `E + S → ES`, `k₋₁` for `ES → E + S`,
`k₂` for `ES → E + P`, `k₃` for `E + I → EI` and `k₋₃` for `EI → E + I`. -/
def rateConstants (k₁ kb k₂ k₃ kb₃ : ℝ) : Reaction → ℝ
  | .bindS => k₁
  | .unbindS => kb
  | .catalysis => k₂
  | .bindI => k₃
  | .unbindI => kb₃

/-- **Solution of the competitive-inhibition system.** Functions `ℝ → ℝ` with a
two-sided derivative at every `t ≥ 0`, `t = 0` included, satisfying
`s' = -k₁ e s + k₋₁ c`, `i' = -k₃ e i + k₋₃ y`, `p' = k₂ c`,
`c' = k₁ e s - (k₋₁ + k₂) c`, `y' = k₃ e i - k₋₃ y`, `e' = -c' - y'`.
The free inhibitor obeys the same binding law as the substrate. -/
structure IsSolution (k₁ kb k₂ k₃ kb₃ : ℝ) (s i e c y p : ℝ → ℝ) : Prop where
  hasDerivAt_substrate : ∀ t, 0 ≤ t → HasDerivAt s (substrateRate k₁ kb (s t) (c t) (e t)) t
  hasDerivAt_inhibitor : ∀ t, 0 ≤ t → HasDerivAt i (substrateRate k₃ kb₃ (i t) (y t) (e t)) t
  hasDerivAt_complex : ∀ t, 0 ≤ t →
    HasDerivAt c (complexRate k₁ kb k₂ (s t) (c t) (e t)) t
  hasDerivAt_inhibitorComplex : ∀ t, 0 ≤ t →
    HasDerivAt y (-substrateRate k₃ kb₃ (i t) (y t) (e t)) t
  hasDerivAt_enzyme : ∀ t, 0 ≤ t →
    HasDerivAt e (-complexRate k₁ kb k₂ (s t) (c t) (e t) +
      substrateRate k₃ kb₃ (i t) (y t) (e t)) t
  hasDerivAt_product : ∀ t, 0 ≤ t → HasDerivAt p (k₂ * c t) t

/-- The substrate dissociation constant `K_S = k₋₁/k₁`. Meaningful for `k₁ > 0`; for `k₁ = 0` the
definition reads the quotient as `0`. -/
noncomputable def substrateDissociation (k₁ kb : ℝ) : ℝ :=
  kb / k₁

/-- **Competitive inhibition without inhibitor is Michaelis–Menten.**
When the inhibitor and inhibitor-complex concentrations are the globally constant zero
function, the competitive-inhibition solution predicate is equivalent to the Michaelis–Menten
solution predicate with the same substrate binding, unbinding and catalytic rates. The inhibitor
binding and unbinding rates are unrestricted because their two rate equations vanish identically.

Source: [J. Eilertsen, S. Schnell and S. Walcher, *Natural parameter conditions
for singular perturbations of chemical and biochemical reaction networks*
(§6.3, Eqs. (74)–(75))][eilertsen2023natural] give the mass-action equations. The formal
equivalence is derived here. -/
public theorem isSolution_zero_inhibitor_iff (k₁ kb k₂ k₃ kb₃ : ℝ) (s e c p : ℝ → ℝ) :
    IsSolution k₁ kb k₂ k₃ kb₃ s (fun _ => 0) e c (fun _ => 0) p ↔
      MathlibExt.Biology.Dynamics.MichaelisMenten.IsSolution k₁ kb k₂ s c e p := by
  constructor
  · intro h
    exact
      { hasDerivAt_substrate := h.hasDerivAt_substrate
        hasDerivAt_complex := h.hasDerivAt_complex
        hasDerivAt_enzyme := by
          intro t ht
          simpa [substrateRate] using h.hasDerivAt_enzyme t ht
        hasDerivAt_product := h.hasDerivAt_product }
  · intro h
    exact
      { hasDerivAt_substrate := h.hasDerivAt_substrate
        hasDerivAt_inhibitor := by
          intro t ht
          simpa [substrateRate] using (hasDerivAt_const (x := t) (c := (0 : ℝ)))
        hasDerivAt_complex := h.hasDerivAt_complex
        hasDerivAt_inhibitorComplex := by
          intro t ht
          simpa [substrateRate] using (hasDerivAt_const (x := t) (c := (0 : ℝ)))
        hasDerivAt_enzyme := by
          intro t ht
          simpa [substrateRate] using h.hasDerivAt_enzyme t ht
        hasDerivAt_product := h.hasDerivAt_product }

/-- **Mass-action system of the competitive-inhibition mechanism.**
With `k₁, k₂, k₃, k₋₃ > 0` and `k₋₁ ≥ 0`, the mass-action vector field of
the competitive-inhibition network at each species is the rate of the displayed system:
`s' = -k₁ e s + k₋₁ c`, `i' = -k₃ e i + k₋₃ y`, `p' = k₂ c`,
`c' = k₁ e s - (k₋₁ + k₂) c`, `y' = k₃ e i - k₋₃ y`, `e' = -c' - y'`.
Eilertsen, Schnell and Walcher write it with the conservation laws `e = e₀ - c₁ - c₂` and
`i = i₀ - c₂` substituted (`c₁ = c`, `c₂ = y`), as the three equations (75):
`s' = -k₁ (e₀ - c₁ - c₂) s + k₋₁ c₁`, `c₁' = k₁ (e₀ - c₁ - c₂) s - (k₋₁ + k₂) c₁`,
`c₂' = k₃ (e₀ - c₁ - c₂) (i₀ - c₂) - k₋₃ c₂`; the two forms agree on the states where those
laws hold.

No sign assumptions on the rate constants `k₁, kb, k₂, k₃, kb₃` are needed for these polynomial
rate identities.

Source: J. Eilertsen, S. Schnell and S. Walcher, Bull. Math. Biol. 85 (2023), article 48,
the network (74) and the system (75) of arXiv:2211.10836v2, Section 6.3. -/
public theorem massActionField_eq_rates (k₁ kb k₂ k₃ kb₃ : ℝ)
    (x : Species → ℝ) :
    competitiveInhibition.massActionField (rateConstants k₁ kb k₂ k₃ kb₃) x Species.S =
      substrateRate k₁ kb (x Species.S) (x Species.ES) (x Species.E) ∧
    competitiveInhibition.massActionField (rateConstants k₁ kb k₂ k₃ kb₃) x Species.I =
      substrateRate k₃ kb₃ (x Species.I) (x Species.EI) (x Species.E) ∧
    competitiveInhibition.massActionField (rateConstants k₁ kb k₂ k₃ kb₃) x Species.E =
      (-complexRate k₁ kb k₂ (x Species.S) (x Species.ES) (x Species.E) +
        substrateRate k₃ kb₃ (x Species.I) (x Species.EI) (x Species.E)) ∧
    competitiveInhibition.massActionField (rateConstants k₁ kb k₂ k₃ kb₃) x Species.ES =
      complexRate k₁ kb k₂ (x Species.S) (x Species.ES) (x Species.E) ∧
    competitiveInhibition.massActionField (rateConstants k₁ kb k₂ k₃ kb₃) x Species.EI =
      -substrateRate k₃ kb₃ (x Species.I) (x Species.EI) (x Species.E) ∧
    competitiveInhibition.massActionField (rateConstants k₁ kb k₂ k₃ kb₃) x Species.P =
      k₂ * x Species.ES
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ReactionNetwork.massActionField, competitiveInhibition, rateConstants,
      Finset.univ, Fintype.elems, substrateRate, complexRate] <;> ring

end WantedExt.Biology.CompetitiveInhibitionWanted
