/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Hopf bifurcation in the predator–prey model with fear, prey refuge and additional food

In Saha, Pal and Melnik's predator–prey model (`Domains.Biology.Ecology.FearRefugeAdditionalFood`),
the coexistence state `E*` undergoes a Hopf bifurcation as the level of fear `ω` crosses a value
`ω_H` at which the trace of the Jacobian at `E*` vanishes, provided the determinant is positive
there and the trace crosses zero with nonzero speed. Recorded here as existence of small
nonconstant periodic solutions for fear levels arbitrarily close to `ω_H`, the conclusion of the
classical Hopf theorem. The well-posedness, the boundary equilibria and the Turing instability of
the same page are proved in `Domains.Biology.Ecology.FearRefugeAdditionalFood`.

Source: S. Saha, S. Pal and R. Melnik, "Analysis of the impact of fear in the presence of
additional food and prey refuge with nonlocal predator–prey models", Ecological Modelling 505
(2025), 111103; numbering and pages of arXiv:2310.01392v3 (the version read): Theorem 3.4
(p. 8), Eq. (13) (p. 23), Appendix A.3 (p. 24), and Section 4.1 (the two Hopf points, p. 12, at
the Table 1 parameters, p. 10).
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Domains.Biology.Ecology.FearRefugeAdditionalFood

@[expose] public section

namespace WantedExt.Biology.Ecology.FearRefugeAdditionalFoodWanted

open Domains.Biology.Ecology.FearRefugeAdditionalFood
open Filter Topology

/-- **Hopf bifurcation at the coexistence state as fear varies.** Let the parameters `P` satisfy
the standing assumptions, and write `P_ω` for `P` with level of fear `ω`. Let `ω_H > 0`, and let
`ω ↦ E*(ω)` be continuous at `ω_H`, with `E*(ω)` a coexistence equilibrium of `P_ω` (both
coordinates positive) for every `ω` near `ω_H`. Suppose that the Jacobian `J` of `P_{ω_H}` at
`E*(ω_H)` has `tr J = 0` and `det J > 0`, and that `ω ↦ tr` of the Jacobian of `P_ω` at `E*(ω)`
has a nonzero derivative at `ω_H`. Then for every `ε > 0` there are a level of fear `ω` with
`|ω - ω_H| < ε` and a nonconstant periodic solution of the model with fear level `ω`, of period
within `ε` of `2π / √(det J)`, that stays within `ε` of `E*(ω_H)`.

The source states a Hopf bifurcation at a unique `ω_H`, the positive root of `tr J(E*) = 0` with
`det J(E*) > 0` (Theorem 3.4, p. 8, with Eq. (13), p. 23); such a root need not be unique, since
at the source's Table 1 parameters (p. 10) there are two (Section 4.1, p. 12), and its
transversality proof (Appendix A.3, p. 24) needs the nonzero derivative of the trace.

Source: S. Saha, S. Pal and R. Melnik, Ecological Modelling 505 (2025), 111103, numbering and
pages of arXiv:2310.01392v3 (the version read): Theorem 3.4 (p. 8), Eq. (13) (p. 23) and
Appendix A.3 (p. 24). -/
public theorem_wanted hopf_bifurcation (P : Params) (hP : P.Admissible) (xe : ℝ → Fin 2 → ℝ)
    {ωH : ℝ} (hωH : 0 < ωH) (hcont : ContinuousAt xe ωH)
    (heq : ∀ᶠ ω in 𝓝 ωH,
      ({ P with ω := ω } : Params).field (xe ω) = 0 ∧ 0 < xe ω 0 ∧ 0 < xe ω 1)
    (htr : (({ P with ω := ωH } : Params).jac (xe ωH)).trace = 0)
    (hdet : 0 < (({ P with ω := ωH } : Params).jac (xe ωH)).det)
    (hderiv : deriv (fun ω => (({ P with ω := ω } : Params).jac (xe ω)).trace) ωH ≠ 0) :
    ∀ ε > 0, ∃ ω T : ℝ, ∃ γ : ℝ → Fin 2 → ℝ, |ω - ωH| < ε ∧ 0 < T ∧
      |T - 2 * Real.pi / Real.sqrt (({ P with ω := ωH } : Params).jac (xe ωH)).det| < ε ∧
      (∀ t, HasDerivAt γ (({ P with ω := ω } : Params).field (γ t)) t) ∧
      (∀ t, γ (t + T) = γ t) ∧ (∃ t, γ t ≠ γ 0) ∧ ∀ t, dist (γ t) (xe ωH) < ε

end WantedExt.Biology.Ecology.FearRefugeAdditionalFoodWanted
