/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.TwoTypeBirthDeath
public import Mathlib.Probability.HasLaw

/-!
# Growth-rate trichotomy for mutants in the two-type birth–death model

Cheek and Antal's large-time and large-population limits for the two-type model of
`Domains.Biology.CancerGenomics.TwoTypeBirthDeath`: wildtype cells form a linear birth–death
process `A(t)` with birth rate `αA ≥ 0`, death rate `βA ≥ 0` and fitness `λA = αA - βA > 0`,
started from `A₀ ∈ ℕ` cells; mutations occur as a Cox process `K(t)` with intensity `ν A(t)`,
`ν > 0`, at times `T_i`; and each mutation founds an independent clone, a linear birth–death
process with birth rate `αB ≥ 0`, death rate `βB ≥ 0` and fitness `λB = αB - βB`, started from
one cell. The mutant population is `B(t) = ∑_{i=1}^{K(t)} Y_i(t - T_i)`.

`growthRateTrichotomy` states, under these hypotheses:

* the classical limit `e^{-λA t} A(t) → W` almost surely, the law of `W` as that of
  `∑_{i=1}^{A₀} χ_i ψ_i` with independent `χ_i ~ Bernoulli(λA/αA)` and `ψ_i ~ Exp(λA/αA)`, and
  the almost-sure equality of `{W = 0}` with the wildtype extinction event;
* the large-time trichotomy for `B(t)`: almost surely `e^{-λA t} B(t) → ν W / (λA - λB)` if
  `λA > λB`, `t⁻¹ e^{-λA t} B(t) → ν W` if `λA = λB`, and `e^{-λB t} B(t)` converges to a finite
  limit `V` if `λA < λB`;
* the limits of `B(τ_n)` and `B(σ_n)` at the hitting times
  `τ_n = inf {t ≥ 0 : A(t) ≥ n}` and `σ_n = inf {t ≥ 0 : A(t) + B(t) ≥ n}`, almost surely on
  `{W > 0}`.

The deterministic step from the large-time limits to the hitting-time limits is proved along each
sample path in `Domains.Biology.CancerGenomics.TwoTypeBirthDeath`.

## References

* D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
  arXiv:1710.09783v2, Section 2 (model) and Section 3 (Eq. (1), Remark 3.1, Theorem 3.2,
  Corollaries 3.3 and 3.4); published in Ann. Appl. Probab. 28 (2018), 3922–3947,
  <https://doi.org/10.1214/18-AAP1413>.
* S. Janson, *Functional limit theorems for multitype branching processes and generalized Pólya
  urns*, Stochastic Process. Appl. 110 (2004), 177–245, Theorem 3.1 (Theorem 3.2, part 1).
* R. Durrett and S. Moseley, *Evolution of resistance and progression to disease during clonal
  expansion of cancer*, Theor. Popul. Biol. 77 (2010), 42–48, Theorem 2 (Theorem 3.2, part 3).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace WantedExt.Biology.CancerGenomics.TwoTypeBirthDeathWanted

open Domains.Biology.CancerGenomics.TwoTypeBirthDeath

/-- **Growth-rate trichotomy for mutants in the two-type birth–death model.** Let `A₀ ∈ ℕ`, let
the rates `αA, βA, αB, βB` be nonnegative with `λA = αA - βA > 0` and `λB = αB - βB`, and let
`ν > 0`. For the two-type model driven by `noiseLaw`, with wildtype population `A(t)`
(`wildSize`), mutant population `B(t)` (`mutantSize`), hitting times `τ_n` (`wildHittingTime`) and
`σ_n` (`totalHittingTime`), `W` the limit of `e^{-λA t} A(t)` (`wildLimit`) and `V` the limit of
`e^{-λB t} B(t)` (`mutantLimit`):

1. almost surely `e^{-λA t} A(t) → W`; `W` has the law of `∑_{i=1}^{A₀} χ_i ψ_i` with
   independent `χ_i ~ Bernoulli(λA/αA)` and `ψ_i ~ Exp(λA/αA)`, the `A₀`-fold convolution
   `wildLimitLaw` of the law of `χ_i ψ_i`; and `{W = 0}` agrees almost surely with the extinction
   event `{A(t) = 0 for some t ≥ 0}`;
2. almost surely: if `λA > λB`, `e^{-λA t} B(t) → ν W / (λA - λB)`; if `λA = λB`,
   `t⁻¹ e^{-λA t} B(t) → ν W`; and if `λA < λB`, `e^{-λB t} B(t) → V`;
3. almost surely on `{W > 0}`: if `λA > λB`, `n⁻¹ B(τ_n) → ν / (λA - λB)`; if `λA = λB`,
   `(n log n)⁻¹ B(τ_n) → ν / λA`; and if `λA < λB`, `n^{-λB/λA} B(τ_n) → V W^{-λB/λA}`;
4. almost surely on `{W > 0}`: if `λA > λB`, `n⁻¹ B(σ_n) → ν / (λA - λB + ν)`; if `λA = λB`,
   `n⁻¹ log(n) (n - B(σ_n)) → λA / ν`; and if `λA < λB`,
   `n^{-λA/λB} (n - B(σ_n)) → V^{-λA/λB} W`.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 2, and Section 3, Eq. (1), Remark 3.1, Theorem 3.2, Corollaries 3.3
and 3.4; Ann. Appl. Probab. 28 (2018), 3922–3947. -/
public theorem_wanted growthRateTrichotomy {A₀ : ℕ} {αA βA αB βB ν : ℝ} (hαA : 0 ≤ αA)
    (hβA : 0 ≤ βA) (hαB : 0 ≤ αB) (hβB : 0 ≤ βB) (hlA : 0 < αA - βA) (hν : 0 < ν) :
    ((∀ᵐ ω ∂noiseLaw, Tendsto (fun t ↦ Real.exp (-(αA - βA) * t) * wildSize A₀ αA βA t ω)
        atTop (𝓝 (wildLimit A₀ αA βA ω))) ∧
      HasLaw (wildLimit A₀ αA βA) (wildLimitLaw ((αA - βA) / αA) A₀) noiseLaw ∧
      {ω | wildLimit A₀ αA βA ω = 0} =ᵐ[noiseLaw]
        {ω | ∃ t, 0 ≤ t ∧ wildSize A₀ αA βA t ω = 0}) ∧
    ((αB - βB < αA - βA → ∀ᵐ ω ∂noiseLaw,
        Tendsto (fun t ↦ Real.exp (-(αA - βA) * t) * mutantSize A₀ αA βA αB βB ν t ω) atTop
          (𝓝 (ν / ((αA - βA) - (αB - βB)) * wildLimit A₀ αA βA ω))) ∧
      (αB - βB = αA - βA → ∀ᵐ ω ∂noiseLaw,
        Tendsto (fun t ↦ t⁻¹ * Real.exp (-(αA - βA) * t) * mutantSize A₀ αA βA αB βB ν t ω)
          atTop (𝓝 (ν * wildLimit A₀ αA βA ω))) ∧
      (αA - βA < αB - βB → ∀ᵐ ω ∂noiseLaw,
        Tendsto (fun t ↦ Real.exp (-(αB - βB) * t) * mutantSize A₀ αA βA αB βB ν t ω) atTop
          (𝓝 (mutantLimit A₀ αA βA αB βB ν ω)))) ∧
    ((αB - βB < αA - βA → ∀ᵐ ω ∂noiseLaw, 0 < wildLimit A₀ αA βA ω →
        Tendsto (fun n : ℕ ↦
            (n : ℝ)⁻¹ * mutantSize A₀ αA βA αB βB ν (wildHittingTime A₀ αA βA n ω) ω)
          atTop (𝓝 (ν / ((αA - βA) - (αB - βB))))) ∧
      (αB - βB = αA - βA → ∀ᵐ ω ∂noiseLaw, 0 < wildLimit A₀ αA βA ω →
        Tendsto (fun n : ℕ ↦ ((n : ℝ) * Real.log n)⁻¹ *
            mutantSize A₀ αA βA αB βB ν (wildHittingTime A₀ αA βA n ω) ω)
          atTop (𝓝 (ν / (αA - βA)))) ∧
      (αA - βA < αB - βB → ∀ᵐ ω ∂noiseLaw, 0 < wildLimit A₀ αA βA ω →
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-((αB - βB) / (αA - βA))) *
            mutantSize A₀ αA βA αB βB ν (wildHittingTime A₀ αA βA n ω) ω)
          atTop (𝓝 (mutantLimit A₀ αA βA αB βB ν ω *
            wildLimit A₀ αA βA ω ^ (-((αB - βB) / (αA - βA))))))) ∧
    ((αB - βB < αA - βA → ∀ᵐ ω ∂noiseLaw, 0 < wildLimit A₀ αA βA ω →
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
            mutantSize A₀ αA βA αB βB ν (totalHittingTime A₀ αA βA αB βB ν n ω) ω)
          atTop (𝓝 (ν / ((αA - βA) - (αB - βB) + ν)))) ∧
      (αB - βB = αA - βA → ∀ᵐ ω ∂noiseLaw, 0 < wildLimit A₀ αA βA ω →
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log n *
            (n - mutantSize A₀ αA βA αB βB ν (totalHittingTime A₀ αA βA αB βB ν n ω) ω))
          atTop (𝓝 ((αA - βA) / ν))) ∧
      (αA - βA < αB - βB → ∀ᵐ ω ∂noiseLaw, 0 < wildLimit A₀ αA βA ω →
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-((αA - βA) / (αB - βB))) *
            (n - mutantSize A₀ αA βA αB βB ν (totalHittingTime A₀ αA βA αB βB ν n ω) ω))
          atTop (𝓝 (mutantLimit A₀ αA βA αB βB ν ω ^ (-((αA - βA) / (αB - βB))) *
            wildLimit A₀ αA βA ω))))

end WantedExt.Biology.CancerGenomics.TwoTypeBirthDeathWanted
