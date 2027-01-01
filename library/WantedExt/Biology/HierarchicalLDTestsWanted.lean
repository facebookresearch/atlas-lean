/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Domains.Biology.StatisticalGenetics.JointCumulantReparametrization

/-!
# Bottom-up and top-down hierarchical LD association tests

Case–control tests of haplotype association on unphased genotypes, written in the joint-cumulant
(LD) parameters of the haplotype frequencies: the full test of equal parameters, the bottom-up
tests that constrain only the parameters of chosen orders, and the top-down tests that free only
the parameters of chosen orders under the alternative.
-/

@[expose] public section

namespace WantedExt.Biology.HierarchicalLDTestsWanted

open Finset MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.JointCumulantReparametrizationWanted

/-- The open simplex `Θ` of haplotype frequency vectors on `M` biallelic loci: every frequency
lies in `(0, 1)` and the frequencies sum to `1`. It is empty for `M = 0`.

Source: B. Balliu, J. J. Houwing-Duistermaat and S. Böhringer, "Powerful testing via hierarchical
linkage disequilibrium in haplotype association studies", Biometrical Journal 61(3) (2019), 747–768,
Section 2.1, "Basic notation and assumptions", https://doi.org/10.1002/bimj.201800053. -/
def haplotypeSimplex (M : ℕ) : Set (Haplotype M → ℝ) :=
  {θ | (∀ h, 0 < θ h ∧ θ h < 1) ∧ ∑ h, θ h = 1}

/-- An unphased genotype on `M` biallelic loci: the number `0`, `1` or `2` of copies of the allele
coded `true` at each locus.

Source: B. Balliu, J. J. Houwing-Duistermaat and S. Böhringer, "Powerful testing via hierarchical
linkage disequilibrium in haplotype association studies", Biometrical Journal 61(3) (2019), 747–768,
Section 2.1, "Basic notation and assumptions", https://doi.org/10.1002/bimj.201800053. -/
abbrev UnphasedGenotype (M : ℕ) := Fin M → Fin 3

/-- The set `S(g)` of diplotypes, ordered pairs of haplotypes, consistent with a genotype `g`: at
every locus the two haplotypes carry `g` copies of the allele coded `true` in total.

Source: B. Balliu, J. J. Houwing-Duistermaat and S. Böhringer, "Powerful testing via hierarchical
linkage disequilibrium in haplotype association studies", Biometrical Journal 61(3) (2019), 747–768,
Section 2.1, "Basic notation and assumptions", https://doi.org/10.1002/bimj.201800053. -/
def consistentDiplotypes {M : ℕ} (g : UnphasedGenotype M) : Finset (Haplotype M × Haplotype M) :=
  univ.filter fun d => ∀ j, (d.1 j).toNat + (d.2 j).toNat = (g j : ℕ)

/-- The sum `∑_{(h₁, h₂) ∈ S(g)} θ_{h₁} θ_{h₂}` for a genotype `g` and a vector `θ` indexed by
haplotypes: for haplotype frequencies `θ`, the probability of `g` under Hardy–Weinberg
equilibrium.

Source: B. Balliu, J. J. Houwing-Duistermaat and S. Böhringer, "Powerful testing via hierarchical
linkage disequilibrium in haplotype association studies", Biometrical Journal 61(3) (2019), 747–768,
Section 2.1, likelihood `L₀`, https://doi.org/10.1002/bimj.201800053. -/
noncomputable def unphasedGenotypeProb {M : ℕ} (θ : Haplotype M → ℝ) (g : UnphasedGenotype M) :
    ℝ :=
  ∑ d ∈ consistentDiplotypes g, θ d.1 * θ d.2

/-- The likelihood `L₀(G; θ) = ∏ᵢ ∑_{(h₁, h₂) ∈ S(Gᵢ)} θ_{h₁} θ_{h₂}` of a sample `G` of unphased
genotypes under Hardy–Weinberg equilibrium with haplotype frequencies `θ`.

Source: B. Balliu, J. J. Houwing-Duistermaat and S. Böhringer, "Powerful testing via hierarchical
linkage disequilibrium in haplotype association studies", Biometrical Journal 61(3) (2019), 747–768,
Section 2.1, likelihood `L₀`, https://doi.org/10.1002/bimj.201800053. -/
noncomputable def unphasedLikelihood {M n : ℕ} (θ : Haplotype M → ℝ)
    (G : Fin n → UnphasedGenotype M) : ℝ :=
  ∏ i, unphasedGenotypeProb θ (G i)

/-- The measure with mass `unphasedGenotypeProb θ g` at each genotype `g`, negative values read
as `0`: for haplotype frequencies `θ`, the law of one unphased genotype under Hardy–Weinberg
equilibrium.

Source: B. Balliu, J. J. Houwing-Duistermaat and S. Böhringer, "Powerful testing via hierarchical
linkage disequilibrium in haplotype association studies", Biometrical Journal 61(3) (2019), 747–768,
Section 2.1, "Basic notation and assumptions", https://doi.org/10.1002/bimj.201800053. -/
noncomputable def unphasedGenotypeLaw {M : ℕ} (θ : Haplotype M → ℝ) :
    Measure (UnphasedGenotype M) :=
  ∑ g, ENNReal.ofReal (unphasedGenotypeProb θ g) • Measure.dirac g

/-- The case–control likelihood `L(G; θ) = L₀(G^{ca}; θ^{ca}) L₀(G^{co}; θ^{co})` of case
genotypes `Gca` and control genotypes `Gco`, at the pair `p = (θ^{ca}, θ^{co})` of case and
control haplotype frequencies.

Source: B. Balliu, J. J. Houwing-Duistermaat and S. Böhringer, "Powerful testing via hierarchical
linkage disequilibrium in haplotype association studies", Biometrical Journal 61(3) (2019), 747–768,
Section 2.1, case–control likelihood, https://doi.org/10.1002/bimj.201800053. -/
noncomputable def caseControlLikelihood {M n₁ n₂ : ℕ}
    (p : (Haplotype M → ℝ) × (Haplotype M → ℝ)) (Gca : Fin n₁ → UnphasedGenotype M)
    (Gco : Fin n₂ → UnphasedGenotype M) : ℝ :=
  unphasedLikelihood p.1 Gca * unphasedLikelihood p.2 Gco

/-- The unrestricted parameter set `Θ²` of pairs `(θ^{ca}, θ^{co})` of case and control haplotype
frequencies.

Source: B. Balliu, J. J. Houwing-Duistermaat and S. Böhringer, "Powerful testing via hierarchical
linkage disequilibrium in haplotype association studies", Biometrical Journal 61(3) (2019), 747–768,
Equations (1) and (4), https://doi.org/10.1002/bimj.201800053. -/
def alternativeSpace (M : ℕ) : Set ((Haplotype M → ℝ) × (Haplotype M → ℝ)) :=
  haplotypeSimplex M ×ˢ haplotypeSimplex M

/-- The null set of the full test: pairs in `Θ²` whose joint-cumulant (LD) parameters
`δ_s = cumulant θ s` agree for every nonempty set `s` of loci.

Source: B. Balliu, J. J. Houwing-Duistermaat and S. Böhringer, "Powerful testing via hierarchical
linkage disequilibrium in haplotype association studies", Biometrical Journal 61(3) (2019), 747–768,
Section 2.5, Equation (4), https://doi.org/10.1002/bimj.201800053. -/
def fullNull (M : ℕ) : Set ((Haplotype M → ℝ) × (Haplotype M → ℝ)) :=
  {p ∈ alternativeSpace M | ∀ s : Finset (Fin M), s.Nonempty → cumulant p.1 s = cumulant p.2 s}

/-- The null set of the bottom-up test for a set `P` of orders: pairs in `Θ²` whose LD parameters
`δ_s` agree for every nonempty set `s` of loci with `|s| ∈ P`.

Source: B. Balliu, J. J. Houwing-Duistermaat and S. Böhringer, "Powerful testing via hierarchical
linkage disequilibrium in haplotype association studies", Biometrical Journal 61(3) (2019), 747–768,
Section 2.5, "Bottom-Up tests (BU)", https://doi.org/10.1002/bimj.201800053. -/
def bottomUpNull (M : ℕ) (P : Finset ℕ) : Set ((Haplotype M → ℝ) × (Haplotype M → ℝ)) :=
  {p ∈ alternativeSpace M | ∀ s : Finset (Fin M), s.Nonempty → s.card ∈ P →
    cumulant p.1 s = cumulant p.2 s}

/-- The alternative set of the top-down test for a set `P` of orders: pairs in `Θ²` whose LD
parameters `δ_s` agree for every nonempty set `s` of loci with `|s| ∉ P`.

Source: B. Balliu, J. J. Houwing-Duistermaat and S. Böhringer, "Powerful testing via hierarchical
linkage disequilibrium in haplotype association studies", Biometrical Journal 61(3) (2019), 747–768,
Section 2.5, "Top-Down tests (TD)", https://doi.org/10.1002/bimj.201800053. -/
def topDownAlternative (M : ℕ) (P : Finset ℕ) : Set ((Haplotype M → ℝ) × (Haplotype M → ℝ)) :=
  {p ∈ alternativeSpace M | ∀ s : Finset (Fin M), s.Nonempty → s.card ∉ P →
    cumulant p.1 s = cumulant p.2 s}

/-- The likelihood-ratio statistic `2 (log sup_{Θ₁} L - log sup_{Θ₀} L)` of a null set `Θ₀`
against an alternative set `Θ₁`, for case genotypes `Gca` and control genotypes `Gco`. A supremum
over an empty set or of values not bounded above is read as `0`, and `log x = log |x|` with
`log 0 = 0`.

Source: B. Balliu, J. J. Houwing-Duistermaat and S. Böhringer, "Powerful testing via hierarchical
linkage disequilibrium in haplotype association studies", Biometrical Journal 61(3) (2019), 747–768,
Section 2.1, statistic `LR`, which writes it with maximum likelihood estimates,
https://doi.org/10.1002/bimj.201800053. -/
noncomputable def caseControlLRStat {M n₁ n₂ : ℕ}
    (Θ₀ Θ₁ : Set ((Haplotype M → ℝ) × (Haplotype M → ℝ))) (Gca : Fin n₁ → UnphasedGenotype M)
    (Gco : Fin n₂ → UnphasedGenotype M) : ℝ :=
  2 * (Real.log (⨆ p : Θ₁, caseControlLikelihood p.1 Gca Gco) -
    Real.log (⨆ p : Θ₀, caseControlLikelihood p.1 Gca Gco))

/-- **Bottom-up and top-down hierarchical LD association tests.** Take `M` biallelic loci. Let `Θ`
be the open simplex of haplotype frequency vectors `θ = (θ_h)` on the `2^M` haplotypes: every
`θ_h` lies in `(0, 1)` and they sum to `1` (for `M = 0` it is empty and the statement is vacuous).
For a nonempty set `s` of loci let `δ_s(θ)` be the joint cumulant, under `θ`, of the indicators of
the allele coded `true` at the loci of `s`: the LD parameter of order `|s|`. An unphased genotype
`g` gives the number `0`, `1` or `2` of copies of that allele at each locus; under Hardy–Weinberg
equilibrium with frequencies `θ` it has probability `P_θ(g) = ∑_{(h₁, h₂) ∈ S(g)} θ_{h₁} θ_{h₂}`,
where `S(g)` is the set of ordered pairs of haplotypes that carry `g` copies in total at every
locus. For case genotypes `G^{ca}` and control genotypes `G^{co}`, the likelihood of a pair
`(θ^{ca}, θ^{co}) ∈ Θ²` is `L = ∏ᵢ P_{θ^{ca}}(G^{ca}_i) ∏ⱼ P_{θ^{co}}(G^{co}_j)`, and the
likelihood-ratio statistic of a null set `Θ₀ ⊆ Θ²` is `2 (log sup_{Θ²} L - log sup_{Θ₀} L)`, with
suprema of the likelihood itself rather than maximum likelihood estimates.

Let a case–control study have `n_ca(n)` cases and `n_co(n)` controls: the first `n_ca(n)` terms
of a sequence of case genotypes and the first `n_co(n)` terms of a sequence of control genotypes,
all independent, the case genotypes with the law `P_{θ^{ca}}` and the control genotypes with the
law `P_{θ^{co}}`, where `(θ^{ca}, θ^{co}) ∈ Θ²`. Assume that the total sample size
`n_ca(n) + n_co(n)` tends to infinity and that the case fraction `n_ca(n) / (n_ca(n) + n_co(n))`
tends to some `ρ ∈ (0, 1)`. Then:

* (full test) the full null set, of the pairs in `Θ²` with `δ_s(θ^{ca}) = δ_s(θ^{co})` for every
  nonempty `s`, is the set of pairs with `θ^{ca} = θ^{co}`, the null set of the standard global
  haplotype test;
* (degrees of freedom) for `P ⊆ {1, …, M}`, there are `∑_{k ∈ P} (M choose k)` nonempty sets `s`
  of loci with `|s| ∈ P`;
* (full test limit) if `θ^{ca} = θ^{co}`, the likelihood-ratio statistic of the full null set
  converges in distribution to the `χ²` law with `2^M - 1` degrees of freedom;
* (bottom-up limit) for `P ⊆ {1, …, M}`, if `(θ^{ca}, θ^{co})` lies in the bottom-up null set for
  `P`, of the pairs in `Θ²` with `δ_s(θ^{ca}) = δ_s(θ^{co})` for every nonempty `s` with
  `|s| ∈ P`, the likelihood-ratio statistic of that set converges in distribution to the `χ²` law
  with `∑_{k ∈ P} (M choose k)` degrees of freedom.

The `χ²` law with `k` degrees of freedom is the law of `∑_{i < k} Zᵢ²` for independent standard
normal `Zᵢ`; for `k = 0`, as when `P` is empty, it is the point mass at `0`. A top-down test for
`P` tests the full null set against the pairs in `Θ²` with `δ_s(θ^{ca}) = δ_s(θ^{co})` for every
nonempty `s` with `|s| ∉ P`; the statement makes no claim about it.

The source asserts the `χ²` limit of the full test "from standard likelihood theory" and does not
prove it. Of the bottom-up tests it says only that they have reduced degrees of freedom and, in
its Discussion, gives `7 + (7 choose 2) = 28` degrees of freedom for testing allele frequencies and
pairwise LD on seven loci; it gives no general count and no limit law for them, and proves
neither. It states no sampling regime: the one above is an assumption of this statement.

Source: B. Balliu, J. J. Houwing-Duistermaat and S. Böhringer, "Powerful testing via hierarchical
linkage disequilibrium in haplotype association studies", Biometrical Journal 61(3) (2019), 747–768,
Section 2.1 (likelihood and Equation (1)), Section 2.5 (Equation (4), "Bottom-Up tests (BU)" and
"Top-Down tests (TD)") and Section 5 (Discussion), https://doi.org/10.1002/bimj.201800053. -/
public theorem_wanted hierarchical_ld_tests (M : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (θca θco : Haplotype M → ℝ) (hθ : (θca, θco) ∈ alternativeSpace M)
    (Xca Xco : ℕ → Ω → UnphasedGenotype M)
    (hca : ∀ i, HasLaw (Xca i) (unphasedGenotypeLaw θca) μ)
    (hco : ∀ i, HasLaw (Xco i) (unphasedGenotypeLaw θco) μ)
    (hind : iIndepFun (fun k : ℕ ⊕ ℕ => Sum.elim Xca Xco k) μ)
    (nca nco : ℕ → ℕ) (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hN : Tendsto (fun n => nca n + nco n) atTop atTop)
    (hfrac : Tendsto (fun n => (nca n : ℝ) / (nca n + nco n)) atTop (𝓝 ρ)) :
    fullNull M = {p ∈ alternativeSpace M | p.1 = p.2} ∧
    (∀ P ⊆ Finset.Icc 1 M,
      (univ.filter fun s : Finset (Fin M) => s.Nonempty ∧ s.card ∈ P).card =
        ∑ k ∈ P, M.choose k) ∧
    (θca = θco →
      TendstoInDistribution
        (fun n ω => caseControlLRStat (fullNull M) (alternativeSpace M)
          (fun i : Fin (nca n) => Xca i ω) (fun i : Fin (nco n) => Xco i ω))
        atTop (fun z : Fin (2 ^ M - 1) → ℝ => ∑ i, z i ^ 2) (fun _ => μ)
        (Measure.pi fun _ => gaussianReal 0 1)) ∧
    (∀ P ⊆ Finset.Icc 1 M, (θca, θco) ∈ bottomUpNull M P →
      TendstoInDistribution
        (fun n ω => caseControlLRStat (bottomUpNull M P) (alternativeSpace M)
          (fun i : Fin (nca n) => Xca i ω) (fun i : Fin (nco n) => Xco i ω))
        atTop (fun z : Fin (∑ k ∈ P, M.choose k) → ℝ => ∑ i, z i ^ 2) (fun _ => μ)
        (Measure.pi fun _ => gaussianReal 0 1))

end WantedExt.Biology.HierarchicalLDTestsWanted
