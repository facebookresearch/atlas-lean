/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranching
public import MathlibExt.Probability.BranchingProcess.MultitypeFellerDiffusion
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Reduction of the subcritical quasi-stationary law to `α = -1/2`

In the setting of
`WantedExt.Biology.PopulationGenetics.Diffusion.MultitypeBranchingQuasiStationaryWanted`
(Burden and Griffiths 2023; numbered as in arXiv:2107.13197v3 throughout), write `ζ_{α,θ}(φ)`
for the Laplace transform of the quasi-stationary distribution of the neutral multitype Feller
diffusion (`MathlibExt.Probability.MultitypeFellerDiffusion`) with diffusion coefficient `1/2`,
Malthusian growth parameter `α` and mutation rate matrix `γ = ½ θ (P - 1)` (`mutationRateMatrix`):
the limit as `t → ∞` of the Laplace transform of `X(t)` given survival (`∑ᵢ Xᵢ(t) > 0`).

Any `α < 0` reduces to `α = -1/2` (their Section 5.1): with the substitutions
`φ ↦ φ / (2|α|)` and `θ ↦ θ / (2|α|)`,

`ζ_{α,θ}(φ) = ζ_{-1/2, θ/(2|α|)}(φ/(2|α|))`.
The right-hand side is for the diffusion started at `2|α| · x₀`.

## Main statements

* `quasiStationaryLaplace_subcriticalReduction`: the reduction identity above.

## References

* C. J. Burden and R. C. Griffiths, *The stationary and quasi-stationary properties of neutral
  multi-type branching process diffusions*, Stochastic Models 39 (2023), 185–218,
  doi:10.1080/15326349.2022.2083167; numbered as in arXiv:2107.13197v3: Section 5.1
  (Eqs. (27)–(29)).
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix

namespace WantedExt.Biology.PopulationGenetics.Diffusion
namespace MultitypeBranchingSubcriticalReductionWanted

open MathlibExt.Probability.MultitypeFellerDiffusion
open Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranching

/-- **Reduction of the subcritical quasi-stationary law to `α = -1/2`** (Burden and Griffiths
2023, Section 5.1, numbered as in arXiv:2107.13197v3). Let `P` be a stochastic `d × d` matrix
(`Matrix.rowStochastic`). Let `x₀ᵢ ≥ 0` with `∑ᵢ x₀ᵢ = 1`. For the Malthusian growth parameter
`α < 0` and the overall mutation rate `θ > 0`, let `μ` be a family of measures that solves the
Kolmogorov forward equation (`SolvesForwardEquation`) of the neutral multitype Feller diffusion
with diffusion coefficient `1/2`, growth parameter `α` and mutation rate matrix `γ = ½ θ (P - 1)`
(`mutationRateMatrix θ P`), started at `x₀`, on the exponentials `f(x) = e^{-φ·x}`. Fix `φ` with
`φᵢ > 0` for all `i`, and suppose that the Laplace transform at `φ` of `μ t` conditioned on a
positive total mass (`survivalLaplace`) tends to `ζ` as `t → ∞`. Let `μ'` be a family of measures
that solves the forward equation with diffusion coefficient `1/2`, growth parameter `-1/2` and
mutation rate matrix `γ̃ = ½ θ̃ (P - 1)` for the rescaled rate `θ̃ = θ / (2|α|)`, started at the
rescaled point `2|α| · x₀`, and suppose that the Laplace transform at the rescaled vector
`φ̃ = φ / (2|α|)` of `μ' t` conditioned on a positive total mass tends to `ζ'` as `t → ∞`. Then

`ζ = ζ'`,

i.e. `ζ_{α,θ}(φ) = ζ_{-1/2, θ/(2|α|)}(φ/(2|α|))`. The starting point `2|α| · x₀` of the rescaled
diffusion is the image of `x₀` under the space-time scaling of the source's Section 5.1; the
source presupposes the limits `ζ` and `ζ'`, the Laplace transforms of the quasi-stationary
distributions (its Lemma 1), so the statement takes them as hypotheses. Irreducibility of `P` and
its stationary distribution play no role in the reduction and are not assumed.

Source: C. J. Burden and R. C. Griffiths, "The stationary and quasi-stationary properties of
neutral multi-type branching process diffusions", Stochastic Models 39 (2023), 185–218,
https://doi.org/10.1080/15326349.2022.2083167; numbered as in arXiv:2107.13197v3,
https://arxiv.org/abs/2107.13197v3: Section 5.1 (Eqs. (27)–(29)). -/
theorem_wanted quasiStationaryLaplace_subcriticalReduction {d : ℕ}
    (P : Matrix (Fin d) (Fin d) ℝ)
    (hP : P ∈ rowStochastic ℝ (Fin d))
    (x₀ : Fin d → ℝ) (hx₀_nonneg : ∀ i, 0 ≤ x₀ i) (hx₀_sum : ∑ i, x₀ i = 1)
    (α θ : ℝ) (hα : α < 0) (hθ : 0 < θ)
    (μ : ℝ → Measure (Fin d → ℝ))
    (hμ : SolvesForwardEquation (1 / 2) α (mutationRateMatrix θ P) x₀ μ)
    (φ : Fin d → ℝ) (hφ : ∀ i, 0 < φ i)
    (ζ : ℝ)
    (hζ : Tendsto (fun t => survivalLaplace (μ t) φ) atTop (𝓝 ζ))
    (μ' : ℝ → Measure (Fin d → ℝ))
    (hμ' : SolvesForwardEquation (1 / 2) (-1 / 2)
      (mutationRateMatrix (θ / (2 * |α|)) P) (fun i => 2 * |α| * x₀ i) μ')
    (ζ' : ℝ)
    (hζ' : Tendsto (fun t => survivalLaplace (μ' t) (fun i => φ i / (2 * |α|))) atTop (𝓝 ζ')) :
    ζ = ζ'

end MultitypeBranchingSubcriticalReductionWanted
end WantedExt.Biology.PopulationGenetics.Diffusion
