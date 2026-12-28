/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SecondaryInfectionThreshold
public import Mathlib.Analysis.Asymptotics.Theta

/-!
# Critical connectivity for survival of a secondary infection on a sparse network

The definitions are in `Domains.Biology.Epidemiology.SecondaryInfectionThreshold`.
-/

@[expose] public section

open Asymptotics

namespace Domains.Biology.Epidemiology.SecondaryInfectionThreshold

/-- **Critical connectivity for survival of a secondary infection on a sparse network.** Let
`α > 0`. For rates with equal virulence `β₁ / ρ₁ = β₂ / ρ₂ = α` and relative timescale
`β₁ / β₂ = φ > 0`:

* the critical equation in `α` and `φ` has a least positive solution, the critical connectivity
  `c⋆`;
* on a network of mean degree `c > 0`, the top eigenvalue of the production operator, its
  eigenvalue with a nonnegative eigenfunction, is `c / c⋆`. So it is below `1` exactly when
  `c < c⋆`, and above `1` exactly when `c > c⋆`: by the source's Lemma 1, the secondary infection
  dies out almost surely when `c < c⋆` and survives with positive probability when `c > c⋆`;
* `c⋆ = Θ(φ)` as `φ → ∞` and `c⋆ = Θ(1 / φ)` as `φ → 0⁺`.

The parameters `2 + α + (1 + α) / φ` and `3 + α + (1 + α) / φ` of the hypergeometric functions
are positive, away from the poles of the Gamma function.

The critical equation is the source's eigenvalue equation (Lemma 2, Eq. (9)) at eigenvalue `1`,
written in `α` and `φ`; the source's Theorem 1, Eq. (1), prints it with `α` and `φ` replaced by
`1 / α` and `1 / φ`. The limit of large Erdős–Rényi networks, in which the secondary infection is
the multi-type branching process with this production kernel, and the survival criterion of the
source's Lemma 1 are not formalized here.

Source: [S. Moore, P. Mörters and T. Rogers, *A re-entrant phase transition in the survival of
secondary infections on networks* (Theorem 1 and its scaling relations (2); Section 2, Lemma 1;
Section 3.1, Lemma 2, Eq. (9); Section 3.3, proof of Theorem 1)][moore2018reentrant]; the
equation is Eq. (9) rewritten in `α` and `φ` here. -/
public theorem_wanted criticalConnectivity_secondaryInfection {α : ℝ} (hα : 0 < α) :
    (∀ β₁ ρ₁ β₂ ρ₂ φ : ℝ, 0 < ρ₁ → 0 < ρ₂ → 0 < φ → β₁ = α * ρ₁ → β₂ = α * ρ₂ →
      β₁ = φ * β₂ →
        IsLeast {x | 0 < x ∧ SatisfiesCriticalEquationAlphaPhi α φ x}
            (criticalConnectivity β₁ ρ₁ β₂ ρ₂) ∧
          ∀ c ev : ℝ, 0 < c →
            (IsTopEigenvalue β₁ ρ₁ β₂ ρ₂ c ev ↔ ev = c / criticalConnectivity β₁ ρ₁ β₂ ρ₂)) ∧
      (fun φ => criticalConnectivity α 1 (α / φ) (1 / φ)) =Θ[Filter.atTop] (fun φ => φ) ∧
      (fun φ => criticalConnectivity α 1 (α / φ) (1 / φ)) =Θ[nhdsWithin 0 (Set.Ioi 0)]
        (fun φ => φ⁻¹)

end Domains.Biology.Epidemiology.SecondaryInfectionThreshold
