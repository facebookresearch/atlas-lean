/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SEIRTanhReproduction

/-!
# SEIR dynamics during a hyperbolic-tangent transition

`IsTanhSolution` specialises the time-dependent SEIR system to a single intervention.
-/

namespace Domains.Biology.Epidemiology.SEIRTanhReproduction

/-- **SEIR model with a hyperbolic-tangent reproduction number.** The transition time `T` is
positive and the susceptible, exposed, infectious and recovered populations `S`, `E`, `I`, `Rec`
solve the closed SEIR equations at every `t ≥ 0`, with latency rate `σ`, recovery rate `γ`,
population parameter `N` and contact rate `γ R(t)`. The reproduction number is
`R(t) = R₀ - (1 + tanh ((t - tStar) / T)) / 2 * (R₀ - Rt)`, with pre-intervention value `R₀`,
intervention value `Rt` and adaptation time `tStar`. As in `IsSolution`, the derivatives are
two-sided, division by zero gives zero and no initial conditions are imposed.

Source: K. Linka, M. Peirlinck and E. Kuhl, *The reproduction number of COVID-19 and its
correlation with public health interventions*, Computational Mechanics (2020), Appendix,
Eqs. (18)–(21) (not read; unverified). -/
public abbrev IsTanhSolution (R₀ Rt tStar T σ γ N : ℝ) (S E I Rec : ℝ → ℝ) : Prop :=
  0 < T ∧ IsSolution (reproductionNumber R₀ Rt tStar T) σ γ N S E I Rec

end Domains.Biology.Epidemiology.SEIRTanhReproduction
