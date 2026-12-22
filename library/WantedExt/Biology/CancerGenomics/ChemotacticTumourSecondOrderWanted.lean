/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.ChemotacticTumourControl

/-!
# Second-order sufficient conditions for chemotactic tumour control

Colli, Signori and Sprekels' second-order sufficient optimality condition for the optimal control
problem of `Domains.Biology.CancerGenomics.ChemotacticTumourControl`, the viscous
Cahn–Hilliard–reaction–diffusion tumour model with chemotaxis: with no final-time tracking
(`b₂ = 0`), an admissible control that satisfies the first-order condition and the coercivity
condition (6.10) on a `τ`-critical cone grows quadratically in `L²(Q)²` over admissible controls
that are close in `L^∞(Q)²`, so it is locally optimal.

The source's statement of Theorem 6.1 does not repeat (6.10) among its hypotheses and prints the
growth estimate for all controls in `L^∞(Q)²`; its proof starts from an arbitrary admissible
control and uses (6.10), so here (6.10) is a hypothesis and the estimate is over `U_ad`.

## References

* P. Colli, A. Signori and J. Sprekels, "Second-order analysis of an optimal control problem in
  a phase field tumor growth model with singular potentials and chemotaxis", arXiv:2009.07574
  (2020; v2 2023), Section 6, (C4), (6.1)–(6.10) and Theorem 6.1. Published version: ESAIM
  Control Optim. Calc. Var. 27 (2021), paper No. 73, <https://doi.org/10.1051/cocv/2021072>.
-/

open MeasureTheory Set

namespace WantedExt.Biology.CancerGenomics.ChemotacticTumourSecondOrderWanted

open Domains.Biology.CancerGenomics.ChemotacticTumourControl

/-- **Second-order sufficient optimality condition for chemotactic tumour control.** Assume
`Model.Assumptions` ((W1)–(W4), (S1)–(S4), (2.33)–(2.34) on a smooth bounded domain
`Ω ⊂ ℝ³`), (C1)–(C3) and (C4) `b₂ = 0`. Let `ū ∈ U_ad` have strong solution `(μ̄, φ̄, σ̄)` and
adjoint state `(p, q, r)`, satisfy the first-order condition
`∫_Q (d + b₀ ū) · (u - ū) ≥ 0` for all `u ∈ U_ad`, with `d = (-𝕙(φ̄) p, r)`,
and satisfy the coercivity condition (6.10): for some `δ, τ > 0`,
`D²J_red(ū)[k, k] ≥ δ ‖k‖²_{L²(Q)²}` for every `k` in the `τ`-critical cone `C_τ(ū)`
(`Model.IsSecondOrderCoercive`, with `D²J_red(ū)[k, k]` given by `Model.secondVariation`). Then
there are `ε₁, ε₂ > 0` such that `J(φ, u) ≥ J(φ̄, ū) + ε₁ ‖u - ū‖²_{L²(Q)²}` for every
`u ∈ U_ad` with `‖u - ū‖_{L^∞(Q)²} ≤ ε₂` and every strong solution `(μ, φ, σ)` for `u`. In
particular `ū` is a local minimizer of the reduced cost on `U_ad` in the `L^∞(Q)²` topology.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 6, (C4), (6.7)–(6.10)
and Theorem 6.1. -/
public theorem_wanted secondOrder_sufficient (M : Model) (hM : M.Assumptions) (c : CostData)
    (hc : c.Assumptions M) (hb₂ : c.b₂ = 0) (B : ControlBox) (hB : B.Assumptions M)
    (ū : Control) (hū : ū ∈ M.admissibleControls B) (μb φb σb : SpaceTime → ℝ)
    (hy : M.IsStateSolution ū μb φb σb) (p q r : SpaceTime → ℝ)
    (hadj : M.IsAdjointSolution c ū μb φb σb p q r)
    (hfoc : M.SatisfiesFirstOrderCondition c B ū φb p r) (δ τ : ℝ) (hδ : 0 < δ) (hτ : 0 < τ)
    (hcoer : M.IsSecondOrderCoercive c B ū μb φb σb p q r δ τ) :
    ∃ ε₁ ε₂ : ℝ, 0 < ε₁ ∧ 0 < ε₂ ∧ ∀ u ∈ M.admissibleControls B,
      M.supNorm (u - ū) ≤ ENNReal.ofReal ε₂ → ∀ μ φ σ : SpaceTime → ℝ,
        M.IsStateSolution u μ φ σ → M.cost c φb ū + ε₁ * M.l2NormSq (u - ū) ≤ M.cost c φ u

end WantedExt.Biology.CancerGenomics.ChemotacticTumourSecondOrderWanted
