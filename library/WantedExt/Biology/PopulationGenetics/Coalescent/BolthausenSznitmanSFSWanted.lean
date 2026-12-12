/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanSFS
public import Domains.Biology.PopulationGenetics.Coalescent.LambdaPartitionSFS
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Moments.Covariance

/-!
# Site frequency spectrum of the Bolthausen–Sznitman coalescent

The Bolthausen–Sznitman coalescent is the Λ-coalescent with `Λ` uniform on `[0, 1]` (`volume` on
`unitInterval`): while there are `m` blocks, each particular set of `k ≥ 2` of them merges at rate
`λ_{m,k} = (k - 2)! (m - k)! / (m - 1)!` (`LambdaCoalescent.mergerRate_volume`). For a sample of
`n` genes, its genealogy is the partition-valued chain of
`Domains.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent`, driven by steps of law
`inputMeasure volume n`. `ℓ_{n,b}` (`LambdaPartitionSFS.familyLength volume n b`) is the total
length of the branches that subtend exactly `b` of the `n` genes. Under the infinite-sites model
with mutations at rate `μ` per lineage per unit time (per unit branch length), the number
`SFS_{n,b}` of mutations carried by exactly `b` genes is, given the genealogy, Poisson with mean
`μ ℓ_{n,b}`, independently over `b`. This `μ` is the source's `θ`, and `θ / 2` in the convention
`θ = 4Nu` of `Domains/Biology/README.md` (as in `LambdaSFS.expectedSFS`);
`LambdaPartitionSFS.sfsMeasure volume n μ` is the joint law of the genealogy and of
`N = (SFS_{n,b})_b`, whose points are `(ω, N)`.

Kersting, Siri-Jégousse and Wences (2019) compute the first two moments of the spectrum through
the integrals `L₁`, `L₂`, `L₃` of
`Domains.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanSFS` (Theorem 3.1,
Corollary 3.2), derive the asymptotics of the expected spectrum (Theorem 3.4), with
the function `f₁`, and a law of large numbers in `L²` (Corollary 3.6), and give the law of `ℓ_{n,b}`
for `b > n / 2` with its limit (Theorem 4.1, Corollary 4.2), with the function `G`. The statement
`siteFrequencySpectrum_bolthausenSznitman` collects these results; it differs from the source in
two places, which its documentation explains: on the diagonal `b₁ = b₂` of the second moments,
where the source's formula lacks a factor `2` on its `L₂` term, and in Corollary 3.6, whose limit is
`1` and not the source's `θ`.

The statement does not include Theorem 2.1 and Corollary 2.2 of the source, the expected spectrum
`∫_I f₁(u) du` of the coalescent of an infinite population: they concern the
Bolthausen–Sznitman coalescent on the natural numbers and the asymptotic frequencies of its
blocks, not the coalescents of finite samples.

Source: G. Kersting, A. Siri-Jégousse and A. H. Wences, "Site Frequency Spectrum of the
Bolthausen-Sznitman Coalescent", arXiv:1910.01732v1 (2019), Theorem 3.1, Corollary 3.2,
Theorem 3.4 (i)–(iii), Corollary 3.6, Theorem 4.1 and Corollary 4.2; published in ALEA Lat. Am.
J. Probab. Math. Stat. 18 (2021), 1483–1505, doi:10.30757/alea.v18-53, where these are
Theorem 3.1, Corollary 3.2, Theorem 3.5 (i)–(iii), Corollary 3.7, Theorem 4.1 and Corollary 4.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics unitInterval
open scoped NNReal ENNReal ProbabilityTheory

namespace WantedExt.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanSFSWanted

open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent
open Domains.Biology.PopulationGenetics.Coalescent.LambdaPartitionSFS
open Domains.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanSFS

/-- **Site frequency spectrum of the Bolthausen–Sznitman coalescent** (Kersting, Siri-Jégousse and
Wences 2019, Theorem 3.1, Corollary 3.2, Theorem 3.4 (i)–(iii), Corollary 3.6, Theorem 4.1 and
Corollary 4.2). For the Bolthausen–Sznitman coalescent (`Λ = volume` on `[0, 1]`) of a sample of
`n` genes, driven by steps `ω` of law `inputMeasure volume n`, let `ℓ_{n,b}`
(`familyLength volume n b`, in `ℝ≥0∞`) be the total length of the branches that subtend exactly
`b` genes. For a mutation rate `μ > 0` per lineage per unit time (the source's `θ`; `θ / 2` in
the convention of `Domains/Biology/README.md`), under `sfsMeasure volume n μ`, whose points are
`(ω, N)`, let `SFS_{n,b} = N b`, read in `ℝ`: given `ω`, independent Poisson counts with means
`μ ℓ_{n,b}(ω)`, the numbers of mutations carried by exactly `b` genes under infinite-sites
mutation at rate `μ` per unit branch length.
Expectations of lengths are integrals in `ℝ≥0∞` (`∫⁻`), so that their finiteness is part of the
statement; those of counts are Bochner integrals, and `cov[·, ·; ·]` is Mathlib's covariance. With
the integrals `L₁`, `L₂`, `L₃`, the function `f₁` and the function `G(x) = (1 + e^x) / (π² + x²)` of
`BolthausenSznitmanSFS`, and `c(b₁, b₂) = 2` if `b₁ = b₂` and `1` otherwise:

1. (exact moments; Theorem 3.1, Corollary 3.2) for `1 ≤ b ≤ n - 1`, `E[ℓ_{n,b}] = n L₁(n, b)` and
   `E[SFS_{n,b}] = μ n L₁(n, b)`; for `1 ≤ b₁ ≤ b₂ ≤ n - 1`,
   `E[ℓ_{n,b₁} ℓ_{n,b₂}] = c(b₁, b₂) n L₂(n, b₁, b₂) + n L₃(n, b₁, b₂) 1{b₁ + b₂ ≤ n}` and
   `Cov(SFS_{n,b₁}, SFS_{n,b₂}) = μ² (c(b₁, b₂) n L₂(n, b₁, b₂) + n L₃(n, b₁, b₂) 1{b₁ + b₂ ≤ n} -
   n² L₁(n, b₁) L₁(n, b₂)) + μ n L₁(n, b₁) 1{b₁ = b₂}`;
2. (asymptotic spectrum; Theorem 3.4 (i)–(iii)) as `n → ∞`: `(log n / n) E[SFS_{n,1}] → μ`; for
   a sequence `b_n` with `b_n ≥ 2` (eventually) and `b_n / n → 0`,
   `(b_n (b_n - 1) / n) log²(n / b_n) E[SFS_{n,b_n}] → μ`; and for `u ∈ (0, 1)` and `b_n / n → u`,
   `n E[SFS_{n,b_n}] → μ f₁(u)`;
3. (law of large numbers; Corollary 3.6) for a sequence `b_n` with `b_n ≥ 1` (eventually) and
   `b_n = o(√n / log n)`, `SFS_{n,b_n} / E[SFS_{n,b_n}] → 1` in `L²`: the `L²` norm of
   `SFS_{n,b_n} / E[SFS_{n,b_n}] - 1` (`eLpNorm · 2`) tends to `0`;
4. (high-frequency classes; Theorem 4.1, Corollary 4.2) for `n / 2 < b < n` and `s ≥ 0`,
   `P(ℓ_{n,b} > s) = n / ((n - b) b (b - 1)) ∫₀¹ (Ψ(b - p) - Ψ(1 - p)) /
   (Be(n - b, e^{-s} p) Be(b - 1, 1 - p)) dp`, where `Ψ = Γ' / Γ` (`logDeriv Real.Gamma`) and
   `Be(x, y) = Γ(x) Γ(y) / Γ(x + y)` (`ProbabilityTheory.beta`), so that the law of `ℓ_{n,b}` is
   explicit; and for `u ∈ [1/2, 1)` and a sequence `b_n` with `n / 2 < b_n < n` (eventually) and
   `b_n / n → u`, with `α = log (1 - u) - log u`:
   `(n / log n) P(ℓ_{n,b_n} > 0) → G(α) / (u (1 - u))` and, for every `s ≥ 0`,
   `P((log n) ℓ_{n,b_n} > s | ℓ_{n,b_n} > 0) → G(α - s) / G(α)`.

Two parts differ from the source. In part 1 the source's Theorem 3.1 and Corollary 3.2 have
`c(b₁, b₂) = 1` also for `b₁ = b₂`; their proof (case ii) counts only the times `t₁ ≤ t₂` at which
a block of size `b₁` lies inside a block of size `b₂`, whereas for `b₁ = b₂` the block may be the
same one and the times `t₁ > t₂` contribute as much again. For instance `ℓ_{2,1} = 2 T` with `T`
exponential of mean `1`, so `E[ℓ_{2,1}²] = 8 = 2 · 2 L₂(2, 1, 1) + 2 L₃(2, 1, 1)`, as
`L₂(2, 1, 1) = 1` and `L₃(2, 1, 1) = 2`, while the source's formula gives `6`. In part 3 the source
states the limit `θ`, its mutation rate (here `μ`); the ratio has mean `1`, and the source's proof
shows `Var(SFS_{n,b_n}) = o(E[SFS_{n,b_n}]²)`, which is convergence to `1` in `L²`. The condition
`n / 2 < b_n` in part 4 is the standing assumption of the source's Section 4, under which
Corollary 4.2 is derived from Theorem 4.1; for `u > 1 / 2` it holds eventually anyway. At small
`n` the conventions `Real.log 0 = 0` and `x / 0 = 0` apply, and `SFS_{n,b} = 0` for `b ≥ n`; they
concern finitely many `n` in each limit.

Source: G. Kersting, A. Siri-Jégousse and A. H. Wences, "Site Frequency Spectrum of the
Bolthausen-Sznitman Coalescent", arXiv:1910.01732v1 (2019), Theorem 3.1, Corollary 3.2,
Theorem 3.4 (i)–(iii), Corollary 3.6, Theorem 4.1 and Corollary 4.2 (Theorem 3.1, Corollary 3.2,
Theorem 3.5 (i)–(iii), Corollary 3.7, Theorem 4.1 and Corollary 4.2 of ALEA Lat. Am. J. Probab.
Math. Stat. 18 (2021), 1483–1505, doi:10.30757/alea.v18-53). -/
theorem_wanted siteFrequencySpectrum_bolthausenSznitman (μ : ℝ≥0) (hμ : 0 < μ) :
    -- 1. Theorem 3.1 and Corollary 3.2: first moments
    (∀ n b : ℕ, 1 ≤ b → b < n →
      ∫⁻ ω, familyLength volume n b ω ∂inputMeasure volume n =
          ENNReal.ofReal (n * L₁ n b) ∧
        ∫ x, (x.2 b : ℝ) ∂sfsMeasure volume n μ = (μ : ℝ) * n * L₁ n b) ∧
    -- 1. Theorem 3.1 and Corollary 3.2: second moments and covariances, with the factor `2` of
    -- the diagonal `b₁ = b₂` on the `L₂` term
    (∀ n b₁ b₂ : ℕ, 1 ≤ b₁ → b₁ ≤ b₂ → b₂ < n →
      ∫⁻ ω, familyLength volume n b₁ ω * familyLength volume n b₂ ω ∂inputMeasure volume n =
          ENNReal.ofReal ((if b₁ = b₂ then 2 else 1) * n * L₂ n b₁ b₂ +
            if b₁ + b₂ ≤ n then n * L₃ n b₁ b₂ else 0) ∧
        cov[fun x => (x.2 b₁ : ℝ), fun x => (x.2 b₂ : ℝ); sfsMeasure volume n μ] =
          (μ : ℝ) ^ 2 * ((if b₁ = b₂ then 2 else 1) * n * L₂ n b₁ b₂ +
              (if b₁ + b₂ ≤ n then n * L₃ n b₁ b₂ else 0) - (n : ℝ) ^ 2 * L₁ n b₁ * L₁ n b₂) +
            if b₁ = b₂ then (μ : ℝ) * n * L₁ n b₁ else 0) ∧
    -- 2. Theorem 3.4 (i): singletons
    Tendsto (fun n : ℕ => Real.log n / n * ∫ x, (x.2 1 : ℝ) ∂sfsMeasure volume n μ) atTop
      (𝓝 (μ : ℝ)) ∧
    -- 2. Theorem 3.4 (ii): `b ≥ 2` and `b / n → 0`
    (∀ b : ℕ → ℕ, (∀ᶠ n in atTop, 2 ≤ b n) → Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (b n : ℝ) * ((b n : ℝ) - 1) / n * Real.log ((n : ℝ) / b n) ^ 2 *
          ∫ x, (x.2 (b n) : ℝ) ∂sfsMeasure volume n μ) atTop (𝓝 (μ : ℝ))) ∧
    -- 2. Theorem 3.4 (iii): `b / n → u ∈ (0, 1)`
    (∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ b : ℕ → ℕ, Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 u) →
      Tendsto (fun n : ℕ => (n : ℝ) * ∫ x, (x.2 (b n) : ℝ) ∂sfsMeasure volume n μ) atTop
        (𝓝 ((μ : ℝ) * f₁ u))) ∧
    -- 3. Corollary 3.6: law of large numbers in `L²`, with the limit `1`
    (∀ b : ℕ → ℕ, (∀ᶠ n in atTop, 1 ≤ b n) →
      (fun n : ℕ => (b n : ℝ)) =o[atTop] (fun n : ℕ => Real.sqrt n / Real.log n) →
      Tendsto (fun n : ℕ => eLpNorm (fun x => (x.2 (b n) : ℝ) /
          (∫ y, (y.2 (b n) : ℝ) ∂sfsMeasure volume n μ) - 1) 2 (sfsMeasure volume n μ))
        atTop (𝓝 0)) ∧
    -- 4. Theorem 4.1: the law of `ℓ_{n,b}` for `n / 2 < b < n`
    (∀ n b : ℕ, n < 2 * b → b < n → ∀ s : ℝ, 0 ≤ s →
      (inputMeasure volume n).real {ω | ENNReal.ofReal s < familyLength volume n b ω} =
        (n : ℝ) / (((n : ℝ) - b) * b * ((b : ℝ) - 1)) * ∫ p in (0 : ℝ)..1,
          (logDeriv Real.Gamma (b - p) - logDeriv Real.Gamma (1 - p)) /
            (ProbabilityTheory.beta ((n : ℝ) - b) (Real.exp (-s) * p) *
              ProbabilityTheory.beta ((b : ℝ) - 1) (1 - p))) ∧
    -- 4. Corollary 4.2: `b / n → u ∈ [1/2, 1)`
    (∀ u ∈ Set.Ico (1 / 2 : ℝ) 1, ∀ b : ℕ → ℕ, (∀ᶠ n in atTop, n < 2 * b n ∧ b n < n) →
      Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 u) →
      Tendsto (fun n : ℕ => (n : ℝ) / Real.log n *
          (inputMeasure volume n).real {ω | 0 < familyLength volume n (b n) ω}) atTop
        (𝓝 (G (Real.log (1 - u) - Real.log u) / (u * (1 - u)))) ∧
      ∀ s : ℝ, 0 ≤ s → Tendsto (fun n : ℕ =>
          ((inputMeasure volume n)[|{ω | 0 < familyLength volume n (b n) ω}]).real
            {ω | ENNReal.ofReal s < ENNReal.ofReal (Real.log n) * familyLength volume n (b n) ω})
        atTop (𝓝 (G (Real.log (1 - u) - Real.log u - s) / G (Real.log (1 - u) - Real.log u))))

end WantedExt.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanSFSWanted
