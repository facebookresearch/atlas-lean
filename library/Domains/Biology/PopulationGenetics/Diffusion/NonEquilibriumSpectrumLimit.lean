/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrum
import Domains.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrumTendstoExpectedField

/-!
# The limit theorem for the non-equilibrium allele frequency spectrum

Kaj and Mugal's Theorem 1 for their whole class `𝓕` of test functions: the limit of the mean
pairing with the Poisson random field at time `t`, the two forms of the limit when the test
function vanishes at `1`, and the increase of the time-`t` spectrum to the stationary spectrum.

## Reference

* I. Kaj and C. F. Mugal, *The non-equilibrium allele frequency spectrum in a Poisson random
  field framework*, Theor. Popul. Biol. 111 (2016) 51–64, doi:10.1016/j.tpb.2016.06.003;
  numbering of arXiv:1512.04925v1: Section 3.1 (Theorem 1).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal Topology unitInterval

namespace Domains.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrum

open MathlibExt.Biology.PopulationGenetics.Diffusion (kimuraFixation kimuraSlope prfDensity)
open WantedExt.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrumWanted
  (tendsto_expectedField)

universe u v

/-- **The non-equilibrium allele frequency spectrum** (Kaj and Mugal 2016, Theorem 1).

Let `γ` be a real scaled selection coefficient and `ν ≥ 0` the expected number of new mutations
per generation in the whole population (Kaj and Mugal's `θ`). For every `M : ℕ` let `ξ M` be a
Wright–Fisher diffusion with selection `γ` started at `1 / M`, and for every `x ∈ [0, 1]` let
`η x` be one started at `x`. A population of `M` gene copies has no mutation before time `0`, and
mutations arrive at rate `M ν` per unit of diffusion time, each on an independent path with the
law of `ξ M`; `𝔼⟨𝒳^M_t, f⟩ = expectedField M ν t (ξ M).μ (ξ M).X f` is the mean pairing of `f`
with their frequencies at time `t`. Put `ω_γ = kimuraSlope γ`, `π_γ = afsKernel γ` and
`q_γ = kimuraFixation γ`. For the diffusion `η (1 - y)` let `ℙ_{1-y}(τ₁ ≤ t)` be the probability
that it has fixed by time `t`, and `ℙ*_{1-y}(τ₁ ≤ t)` the same probability conditioned on fixation.

* For every `t ≥ 0` and every `f` in Kaj and Mugal's class `𝓕` (`IsSpectrumTest f`), as `M → ∞`,
  `𝔼⟨𝒳^M_t, f⟩ → ν ω_γ ∫₀¹ (f(y) - f(1) q_γ(y)) ℙ*_{1-y}(τ₁ ≤ t) π_γ(y) dy + ν f(1) ω_γ t`.
* When `f 1 = 0`, the limit is `ν ω_γ ∫₀¹ f(y) ℙ*_{1-y}(τ₁ ≤ t) π_γ(y) dy`, which is equal to
  `ν ∫₀¹ f(y) ℙ_{1-y}(τ₁ ≤ t) / (1 - y) π_0(y) dy`.
* For every `y ∈ (0, 1)` the time-`t` spectrum `ν ω_γ ℙ*_{1-y}(τ₁ ≤ t) π_γ(y)` is nondecreasing in
  `t` and tends as `t → ∞` to the stationary spectrum `ν ω_γ π_γ(y)`, the Sawyer–Hartl density
  `prfDensity (2 * ν) γ y`. -/
theorem tendsto_expectedField_and_tendsto_spectrum {γ : ℝ} (ν : ℝ≥0)
    (ξ : ∀ M : ℕ, WrightFisherStart.{u} γ (1 / M)) (η : ∀ x : I, WrightFisherStart.{v} γ x) :
    (∀ (t : ℝ≥0) (f : ℝ → ℝ), IsSpectrumTest f →
      Tendsto (fun M : ℕ => expectedField M ν t (ξ M).μ (ξ M).X f) atTop
        (𝓝 (ν * kimuraSlope γ * (∫ y : I, (f y - f 1 * kimuraFixation γ y) *
            conditionedFixationCDF (η (σ y)).μ (η (σ y)).X t * afsKernel γ y) +
          ν * f 1 * kimuraSlope γ * t))) ∧
    (∀ (t : ℝ≥0) (f : ℝ → ℝ), IsSpectrumTest f → f 1 = 0 →
      Tendsto (fun M : ℕ => expectedField M ν t (ξ M).μ (ξ M).X f) atTop
        (𝓝 (ν * kimuraSlope γ *
          ∫ y : I, f y * conditionedFixationCDF (η (σ y)).μ (η (σ y)).X t * afsKernel γ y)) ∧
      ν * kimuraSlope γ *
          ∫ y : I, f y * conditionedFixationCDF (η (σ y)).μ (η (σ y)).X t * afsKernel γ y =
        ν * ∫ y : I, f y *
          ((η (σ y)).μ.real {ω | hittingAfter (η (σ y)).X {1} 0 ω ≤ t} / (1 - y)) *
            afsKernel 0 y) ∧
    ∀ y : I, (y : ℝ) ∈ Ioo (0 : ℝ) 1 →
      Monotone (fun t : ℝ≥0 =>
        ν * kimuraSlope γ * conditionedFixationCDF (η (σ y)).μ (η (σ y)).X t * afsKernel γ y) ∧
      Tendsto (fun t : ℝ≥0 =>
        ν * kimuraSlope γ * conditionedFixationCDF (η (σ y)).μ (η (σ y)).X t * afsKernel γ y)
        atTop (𝓝 (ν * kimuraSlope γ * afsKernel γ y)) ∧
      ν * kimuraSlope γ * afsKernel γ y = prfDensity (2 * ν) γ y := by
  refine ⟨fun t f hf => ?_, fun t f hf hf₁ => ⟨tendsto_expectedField ν t ξ η hf hf₁,
    integral_conditionedFixationCDF_eq ν η t f⟩, fun y hy =>
    ⟨(η (σ y)).monotone_spectrum ν hy, (η (σ y)).tendsto_spectrum ?_ ν y,
      mul_kimuraSlope_mul_afsKernel ν γ hy.2.ne⟩⟩
  · exact tendsto_expectedField_of_tendsto_sub ν t ξ η hf
      (tendsto_expectedField ν t ξ η (hf.sub_kimuraFixation γ) (sub_kimuraFixation_one f γ))
  · rw [unitInterval.coe_symm_eq]
    exact sub_pos.2 hy.2

end Domains.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrum
