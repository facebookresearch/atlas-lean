/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrum

/-!
# The non-equilibrium allele frequency spectrum

Kaj and Mugal (2016), Theorem 1, Eq. (8): in the Poisson random field model of
`Domains.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrum`, a population of `M` gene
copies with no segregating mutation at time `0`, in which new mutations arrive at rate `M ν`
per unit time and follow independent Wright–Fisher diffusions with selection `γ` from frequency
`1 / M`, the mean of the pairing of a test function `f ∈ 𝓕₀` with the random field of
derived-allele frequencies at time `t` converges, as `M → ∞`, to

`ν ω_γ ∫₀¹ f(y) ℙ*_{1-y}(τ₁ ≤ t) π_γ(y) dy`,

the stationary spectrum `ν ω_γ π_γ(y)` weighted by the probability that the diffusion started
at `1 - y` and conditioned on fixation has fixed by time `t`.

Source: I. Kaj and C. F. Mugal, *The non-equilibrium allele frequency spectrum in a Poisson
random field framework*, Theor. Popul. Biol. 111 (2016) 51–64, doi:10.1016/j.tpb.2016.06.003,
in the numbering of arXiv:1512.04925v1: Section 2 (the model, Eqs. (1) and (2), the class `𝓕₀`,
Proposition 1) and Section 3.1 (Theorem 1, Eq. (8)). Well-posedness of the martingale problem:
S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley
(1986), ch. 10.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal unitInterval

namespace WantedExt.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrumWanted

open Domains.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrum
open MathlibExt.Biology.PopulationGenetics.Diffusion (kimuraSlope)

/-- **The non-equilibrium allele frequency spectrum** (Kaj and Mugal 2016, Theorem 1,
Eq. (8)).

Let `γ` be a real scaled selection coefficient, `ν ≥ 0` the expected number of new mutations
per generation in the whole population (Kaj and Mugal's `θ`) and `t ≥ 0` a time, in units of
`M` generations for a population of `M` gene copies. For every `M : ℕ` let `ξ M` be a
Wright–Fisher diffusion with selection `γ` started at `1 / M`, and for every `x ∈ [0, 1]` let
`η x` be one started at `x` (`WrightFisherStart`). In the Poisson random field model of a
population of `M` gene copies with no mutation before time `0`, in which mutations arrive at
rate `M ν` per unit time and each follows a path drawn from the law of `ξ M`, let
`𝔼⟨𝒳^M_t, f⟩ = expectedField M ν t (ξ M).μ (ξ M).X f` be the mean of the pairing of `f` with
the random field of derived-allele frequencies at time `t`. Then for every `f` in Kaj and
Mugal's class `𝓕₀` (`IsSpectrumTest f`: `f` measurable and bounded on `[0, 1]`, `f 0 = 0` and
`∫₀¹ y⁻¹ |f y| dy < ∞`; and `f 1 = 0`),

`𝔼⟨𝒳^M_t, f⟩ → ν ω_γ ∫₀¹ f(y) ℙ*_{1-y}(τ₁ ≤ t) π_γ(y) dy` as `M → ∞`,

where `ω_γ = kimuraSlope γ`, `π_γ = afsKernel γ`, the integral is over `y ∈ [0, 1]` with
Lebesgue measure, and `ℙ*_{1-y}(τ₁ ≤ t) = conditionedFixationCDF (η (σ y)).μ (η (σ y)).X t`
(`σ y = 1 - y`) is the probability that the diffusion `η (σ y)`, started at `1 - y` and
conditioned on fixation, has fixed by time `t`.

Kaj and Mugal state the theorem for the diffusion `dξ = γ ξ (1 - ξ) dt + √(ξ (1 - ξ)) dW`;
here it is given by its martingale problem, and the conclusion is for every choice of the
solutions `ξ M` and `η x`. That problem is well posed (Ethier and Kurtz 1986, ch. 10), so both
sides depend only on `γ`, `ν`, `t` and `f`. -/
theorem_wanted tendsto_expectedField {γ : ℝ} (ν t : ℝ≥0)
    (ξ : ∀ M : ℕ, WrightFisherStart γ (1 / M)) (η : ∀ x : I, WrightFisherStart γ x)
    {f : ℝ → ℝ} (hf : IsSpectrumTest f) (hf₁ : f 1 = 0) :
    Tendsto (fun M : ℕ => expectedField M ν t (ξ M).μ (ξ M).X f) atTop
      (𝓝 (ν * kimuraSlope γ *
        ∫ y : I, f y * conditionedFixationCDF (η (σ y)).μ (η (σ y)).X t * afsKernel γ y))

end WantedExt.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrumWanted
