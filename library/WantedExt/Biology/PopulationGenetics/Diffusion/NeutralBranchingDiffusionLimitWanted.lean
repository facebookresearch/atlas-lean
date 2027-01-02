/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Diffusion.NeutralBranchingDiffusionLimit
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix

/-!
# Diffusion limit of a neutral multitype Bienaymé–Galton–Watson process

In a neutral multitype Bienaymé–Galton–Watson process with `d` types, the numbers of offspring per
individual are i.i.d. with mean `λ` and variance `σ² > 0`, and each offspring of a type-`i` parent
has type `j` with probability `r_{ij}`, the type draws being mutually independent and independent
of all offspring numbers. With the time `t = σ² τ / Y(0)` and the scaled population
`X̃(t) = Y(⌊τ⌋) / Y(0)`, in the limit `Y(0) → ∞` with the scaled initial type counts converging to
`x`, `λ → 1`, `σ² > 0` fixed and `r_{ij} → δ_{ij}` with
`α = Y(0) log λ / σ²` and `γ_{ij} = Y(0) (r_{ij} - δ_{ij}) / σ²` fixed, the neutral multitype
branching diffusion with generator `𝓛 = ½ ∑ xᵢ ∂ᵢ² + ∑ᵢ (α xᵢ + ∑ⱼ γⱼᵢ xⱼ) ∂ᵢ` is the diffusion
limit of `X̃` in the sense of Kimura: the infinitesimal moments of one generation, per unit of the
continuum time `σ² / Y(0)` between generations, converge to the coefficients of `𝓛`.

* `infinitesimal_moments_converge`: the infinitesimal mean `E[ΔX̃ᵢ] / Δt → α xᵢ + ∑ⱼ γⱼᵢ xⱼ` and
  the infinitesimal covariance `Cov(ΔX̃ᵢ, ΔX̃ⱼ) / Δt → δᵢⱼ xᵢ` of one generation started from the
  scaled population `x`, with `Δt = σ² / Y(0)`; the generator is identified with these
  coefficients by `generator_eq_drift`.

## Modelling choices

* The source does not prove this: it gives the generator (3) as the diffusion limit under the
  Kimura interpretation and refers to Burden and Wei (2018, Section 3) for the derivation of the
  forward equation. The convergence of the first two infinitesimal moments is the content of that
  interpretation, posed here as an open statement.
* The diffusion limit is meant in the sense of Kimura, as in the source: the convergence of the
  first two infinitesimal moments, with only finite mean and variance of the number of offspring.
  The convergence of the processes themselves would need a control of the tails of the number of
  offspring uniformly in the scaling (for instance the Lindeberg condition), which is not assumed.
* The irreducibility of the rate matrix `γ` assumed in the source plays no role for these moments
  and is not assumed.

## References

* C. J. Burden and R. C. Griffiths, *The stationary and quasi-stationary properties of neutral
  multi-type branching process diffusions*, Stochastic Models 39 (2023), 185–218,
  <https://doi.org/10.1080/15326349.2022.2083167>; read as the preprint arXiv:2107.13197v3 (April
  2022), whose numbering is used: Section 2, Eqs. (1)–(3); the published text was not checked.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.Diffusion.NeutralBranchingDiffusionLimitWanted

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.PopulationGenetics.Diffusion.NeutralBranchingDiffusionLimit

variable {d : ℕ}

/-- **The infinitesimal moments of the scaled population converge.** For every `k`, let one
generation of a neutral multitype branching process start from `y k i` parents of type `i`: the
number of offspring has the law `ν k` on `ℕ` with `ν k {0} > 0`, mean `λ k` and variance `σ²`
(fixed), and an offspring of a parent of type `i` has type `j` with probability `r k i j`
(`IsOffspringVector`, with the offspring vector `W k`). Let `Y(0) = Y0 k → ∞`, `λ k → 1`,
`α_k = Y0 k log (λ k) / σ² → α`, `γ_k i j = Y0 k (r k i j - δ_{ij}) / σ² → γ i j` for a rate
matrix `γ`, and `y k / Y0 k → x`. Then, with the continuum time `Δt = σ² / Y0 k` between generations
and the increment `ΔX̃ᵢ = (W k i - y k i) / Y0 k`, `E[ΔX̃ᵢ] / Δt → α xᵢ + ∑ⱼ γⱼᵢ xⱼ` and
`Cov(ΔX̃ᵢ, ΔX̃ⱼ) / Δt → δᵢⱼ xᵢ`, the drift and the diffusion coefficients of the generator `𝓛`.

`Pr(S = 0) > 0` and the rate-matrix property of `γ` are the source's assumptions; the first is not
needed for these moments and the second follows from the scaling.

Source: Burden and Griffiths (2023), Section 2, Eqs. (1)–(3) and the diffusion limit in the sense
of Kimura of Section 1. The source does not prove this: it gives (3) as the diffusion limit under
the Kimura interpretation and refers to Burden and Wei (2018, Section 3) for the derivation of
the forward equation; the convergence of the first two infinitesimal moments is the content of
that interpretation, posed here as an open statement. -/
theorem_wanted infinitesimal_moments_converge (σ2 α : ℝ) (hσ2 : 0 < σ2)
    (γ : Matrix (Fin d) (Fin d) ℝ) (_hγ : ProbabilityTheory.IsRateMatrix γ) (x : Fin d → ℝ)
    (Y0 : ℕ → ℕ) (hY0 : Tendsto Y0 atTop atTop) (ν : ℕ → Measure ℕ)
    [∀ k, IsProbabilityMeasure (ν k)] (lam : ℕ → ℝ) (_hν0 : ∀ k, 0 < ν k {0})
    (hsq : ∀ k, Integrable (fun s : ℕ => (s : ℝ) ^ 2) (ν k))
    (hmean : ∀ k, ∫ s, (s : ℝ) ∂ν k = lam k)
    (hvar : ∀ k, ∫ s, ((s : ℝ) - lam k) ^ 2 ∂ν k = σ2) (hlam : Tendsto lam atTop (𝓝 1))
    (r : ℕ → Matrix (Fin d) (Fin d) ℝ) (hr_nonneg : ∀ k i j, 0 ≤ r k i j)
    (hr_sum : ∀ k i, ∑ j, r k i j = 1)
    (hα : Tendsto (fun k => (Y0 k : ℝ) * Real.log (lam k) / σ2) atTop (𝓝 α))
    (hγk : ∀ i j, Tendsto (fun k => (Y0 k : ℝ) * (r k i j - if i = j then 1 else 0) / σ2) atTop
      (𝓝 (γ i j)))
    (y : ℕ → Fin d → ℕ) (hy : ∀ i, Tendsto (fun k => (y k i : ℝ) / Y0 k) atTop (𝓝 (x i)))
    (Ω : ℕ → Type) [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    [∀ k, IsProbabilityMeasure (P k)] (S : ∀ k, Fin d → ℕ → Ω k → ℕ)
    (T : ∀ k, Fin d → ℕ → ℕ → Ω k → Fin d) (W : ∀ k, Fin d → Ω k → ℕ)
    (hW : ∀ k, IsOffspringVector (ν k) (r k) (y k) (P k) (S k) (T k) (W k)) :
    (∀ i, Tendsto (fun k => ((Y0 k : ℝ) / σ2) *
      ∫ ω, ((W k i ω : ℝ) - y k i) / Y0 k ∂P k) atTop (𝓝 (driftField α γ x i))) ∧
    (∀ i j, Tendsto (fun k => ((Y0 k : ℝ) / σ2) *
      cov[fun ω => ((W k i ω : ℝ) - y k i) / Y0 k, fun ω => ((W k j ω : ℝ) - y k j) / Y0 k;
        P k]) atTop (𝓝 (if i = j then x i else 0)))

end WantedExt.Biology.PopulationGenetics.Diffusion.NeutralBranchingDiffusionLimitWanted
