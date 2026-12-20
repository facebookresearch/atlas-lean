/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.TumorBirthDeathMutations
public import Domains.Biology.CancerGenomics.TumorFixedSizeHarmonic

/-!
# Exact expected site frequency spectra of birth–death tumours

Gunnarsson, Leder and Foo's exact expected site frequency spectra for the birth–death tumour with
neutral mutations of `Domains.Biology.CancerGenomics.TumorBirthDeathMutations`: division rate `r₀`,
death rate `d₀` (`0 ≤ d₀ < r₀`), `p₀ = d₀ / r₀`, `q₀ = 1 - p₀`, and a law `μ` on `ℕ` of mean `w / 2`
for the number of new mutations of each daughter cell. The three statements are:

* Proposition 1(1), eq. (12): the expected skeleton spectrum at the fixed time `t̃_N = log N / λ₀`,
  conditioned on non-extinction, is `(w / q₀) N ∫₀^{1-1/N} (1 - y) y^{j-1} dy`;
* Proposition 2(1), eq. (20): the expected spectrum of the whole tumour at the fixed time
  `t_N = log (q₀ N + p₀) / λ₀`, conditioned on survival to `t_N`, is
  `w N ∫₀^{1-1/N} (1 - y) y^{j-1} / (1 - p₀ y) dy`;
* Proposition 2(2), eq. (22): the expected spectrum at the time `τ_N` the tumour first has `N`
  cells, conditioned on `τ_N < ∞`, is `(w / q₀) ∑_{k=1}^{N-1} (1 - p₀^{N-k}) h^{(j,N-j)}_{(1,k)}`,
  where `h` solves the harmonic system (23) with the boundary conditions (52).

Analytic facts about the right sides are proved in
`Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum` and
`Domains.Biology.CancerGenomics.TumorFixedSizeHarmonic`: the closed form of the integral of
eq. (12), the large-`N` asymptotics `w N ∑_{k ≥ 0} p₀^k / ((j+k) (j+k+1))` of the right side of
eq. (20) (eq. (21)), the asymptotics of that series as `j → ∞` (`1/j²`, eq. (24)) and as `p₀ → 1`
(`1/j`, eq. (25)), the existence, uniqueness and range of the solution of the harmonic system, and,
for `p₀ = 0`, the value `w N / (j (j+1))` of the right side of eq. (22) for `1 ≤ j ≤ N - 1`
(`fixedSizeSpectrum_zero`).

Source: E. B. Gunnarsson, K. Leder and J. Foo, "Exact site frequency spectra of neutrally evolving
tumors: a transition between power laws reveals a signature of cell viability", Theoretical
Population Biology 142 (2021), 67–90; arXiv:2102.11959v2, Sections 2–4, Propositions 1(1),
2(1) and 2(2), and Appendices A and B. <https://doi.org/10.48550/arXiv.2102.11959>
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum
open Domains.Biology.CancerGenomics.BirthDeathTumourTree (Survives)

namespace WantedExt.Biology.CancerGenomics.TumorSiteFrequencySpectrumWanted

/-- **The expected fixed-time skeleton spectrum** (Gunnarsson–Leder–Foo, Proposition 1(1),
eq. (12)). Let `P` be birth–death parameters (`0 ≤ d₀ < r₀`, `λ₀ = r₀ - d₀`, `q₀ = λ₀ / r₀`), let
`μ` be a probability law on `ℕ` for the number of new mutations of each daughter cell, with mean
`∫ n dμ = w / 2`, and let `t̃_N = log N / λ₀`. For all `N, j ≥ 1`, the expected number of
mutations carried by exactly `j` skeleton cells (cells whose clone never dies out) at time `t̃_N`,
conditioned on the non-extinction event `Ω∞`, is
`E[S̃_j(t̃_N) | Ω∞] = (w / q₀) N ∫₀^{1-1/N} (1 - y) y^{j-1} dy`, which equals
`(w / q₀) N (1 - 1/N)^j (1 / (j (j+1)) + (1/N) (1 / (j+1)))` (`skeletonSpectrumIntegral_eq`).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 1(1), eq. (12),
and Appendix A. -/
public theorem_wanted lintegral_skeletonSiteFrequencySpectrum_skeletonFixedTime
    (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ] (w : ℝ)
    (hμ : ∫⁻ n, (n : ℝ≥0∞) ∂μ = ENNReal.ofReal (w / 2)) {N j : ℕ} (hN : 1 ≤ N) (hj : 1 ≤ j) :
    ∫⁻ ω, P.skeletonSiteFrequencySpectrum ω (P.skeletonFixedTime N) j
        ∂(noiseLaw μ)[|P.survivalEvent] =
      ENNReal.ofReal (w / P.survivalProb * N * skeletonSpectrumIntegral N j)

/-- **The expected fixed-time spectrum of the whole tumour** (Gunnarsson–Leder–Foo,
Proposition 2(1), eq. (20)). Let `P` be birth–death parameters (`0 ≤ d₀ < r₀`, `p₀ = d₀ / r₀`,
`q₀ = 1 - p₀`), let `μ` be a probability law on `ℕ` for the number of new mutations of each daughter
cell, with mean `∫ n dμ = w / 2`, and let `t_N = log (q₀ N + p₀) / λ₀`. For all `N, j ≥ 1`, the
expected number of mutations carried by exactly `j` cells at time `t_N`, conditioned on
`Z₀(t_N) > 0` (the event `Survives 1 r₀ d₀ t_N`, `zero_lt_population_iff`), is
`E[S_j(t_N) | Z₀(t_N) > 0] = w N ∫₀^{1-1/N} (1 - y) y^{j-1} / (1 - p₀ y) dy`. As `N → ∞` the right
side is asymptotic to `w N ∑_{k ≥ 0} p₀^k / ((j+k) (j+k+1))` (`isEquivalent_totalSpectrum`).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 2(1), eqs. (20)
and (21), and Appendix B. -/
public theorem_wanted lintegral_siteFrequencySpectrum_fixedTime
    (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ] (w : ℝ)
    (hμ : ∫⁻ n, (n : ℝ≥0∞) ∂μ = ENNReal.ofReal (w / 2)) {N j : ℕ} (hN : 1 ≤ N) (hj : 1 ≤ j) :
    ∫⁻ ω, P.siteFrequencySpectrum ω (P.fixedTime N) j
        ∂(noiseLaw μ)[|Survives 1 P.divisionRate P.deathRate (P.fixedTime N)] =
      ENNReal.ofReal (w * N * totalSpectrumIntegral P.extinctionProb N j)

/-- **The expected fixed-size spectrum of the whole tumour** (Gunnarsson–Leder–Foo,
Proposition 2(2), eq. (22)). Let `P` be birth–death parameters (`0 ≤ d₀ < r₀`, `p₀ = d₀ / r₀`,
`q₀ = 1 - p₀`), let `μ` be a probability law on `ℕ` for the number of new mutations of each
daughter cell, with mean `∫ n dμ = w / 2`, and let `τ_N = inf {t ≥ 0 | Z₀(t) = N}`. For `N ≥ 2`
and `1 ≤ j ≤ N`, the expected number of mutations carried by exactly `j` cells at time `τ_N`,
conditioned on `τ_N < ∞`, is
`E[S_j(τ_N) | τ_N < ∞] = (w / q₀) ∑_{k=1}^{N-1} (1 - p₀^{N-k}) h^{(j,N-j)}_{(1,k)}`, where
`h^{(j,N-j)} = absorptionProb N p₀ j (N - j)` is the unique solution on
`S_N = {(ℓ, m) | ℓ + m ≤ N}` of the harmonic system (23) with the boundary conditions (52)
(`IsFixedSizeHarmonic`, `eq_absorptionProb`). Without cell death (`d₀ = 0`, so `p₀ = 0` and
`q₀ = 1`) the right side is `w N / (j (j+1))` for `1 ≤ j ≤ N - 1` (`fixedSizeSpectrum_zero`).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 2(2), eqs. (22)
and (23), and Appendix B, eq. (52). -/
public theorem_wanted lintegral_siteFrequencySpectrum_hittingTime
    (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ] (w : ℝ)
    (hμ : ∫⁻ n, (n : ℝ≥0∞) ∂μ = ENNReal.ofReal (w / 2)) {N j : ℕ} (hN : 2 ≤ N) (hj : 1 ≤ j)
    (hjN : j ≤ N) :
    ∫⁻ ω, P.siteFrequencySpectrum ω (P.hittingTime ω N) j ∂(noiseLaw μ)[|P.reachesSize N] =
      ENNReal.ofReal (w / P.survivalProb * fixedSizeSpectrum N P.extinctionProb j)

end WantedExt.Biology.CancerGenomics.TumorSiteFrequencySpectrumWanted
