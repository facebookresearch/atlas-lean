/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.DelayedSEIRCapacity
public import MathlibExt.Dynamics.DelayEquilibriumStability

/-!
# Disease-free stability in the delayed SEIR model with limited care

The stability question concerns the nonlinear delayed system, not just the roots of its
characteristic equation. `Params.IsSolution` uses only the history on `[-τ, 0]`. In the delay
stability predicates a bound on all past times is equivalent here to the same bound on that
interval: one can extend the history constantly to the left without changing the solution.
-/

@[expose] public section

open Set MathlibExt.Dynamics.DelayEquilibriumStability

namespace Domains.Biology.Epidemiology.DelayedSEIRCapacity.Params

/-- **Disease-free stability threshold for delayed SEIR with limited care.** For positive
`b, d, β, γ`, nonnegative `τ, α₁, α₂, μ₁, μ₂` and fixed capacity `0 ≤ c ≤ 1`, consider solutions
with continuous nonnegative histories on `[-τ, 0]`. The disease-free equilibrium `(b/d, 0)` is
Lyapunov stable and locally attracting if `R₀(c) < 1`, and not Lyapunov stable if `R₀(c) > 1`,
where `R₀(c) = b γ β exp(-d τ) / (d K(c))`. There is no assertion at equality.

Source: [S. Çakan, *Dynamic analysis of a mathematical model with health care capacity for
COVID-19 pandemic* (§§2.1–2.4, Theorems 1–2)][cakan2020capacity] (not read; unverified). -/
theorem_wanted diseaseFree_stability (p : Params) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    (p.R₀ c < 1 → IsLocallyAsymptoticallyStable (p.IsSolution c) (p.b / p.d, 0)) ∧
    (1 < p.R₀ c → ¬ IsLyapunovStable (p.IsSolution c) (p.b / p.d, 0))

end Domains.Biology.Epidemiology.DelayedSEIRCapacity.Params
