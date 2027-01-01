/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.MinimumHypergeometric
public import Mathlib.Data.List.Nodup
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Ranked hypergeometric enrichment test

A background universe `U` of `N` annotated genes contains a pathway `S` of `K` genes, and a
candidate list `l` of distinct genes of `U` is ranked by decreasing significance. For each prefix
length `n`, `kₙ` pathway genes lie among the first `n` genes of `l`, and `P(n)` is the
hypergeometric upper tail at `kₙ`. The ranked hypergeometric test reports the minimum
`P_pathway` of `P(n)` over the prefixes, the least prefix length `G` attaining it, and the pathway
genes among the first `G` genes of `l`. The minimum hypergeometric score
`Domains.Biology.Omics.MinimumHypergeometric.mHGScore` is the analogous minimum over the cutoffs
`1 ≤ n < N` of a full ranked universe. The procedural steps that follow the test (adjusting the
minima over pathways for multiple testing by Holm–Bonferroni, with the universe restricted to the
annotated genes) are not formalized here.

## Main definitions

* `prefixPathwayCount`: the number `kₙ` of pathway genes among the first `n` genes.
* `prefixPValue`: the prefix p-value `P(n)`, the hypergeometric upper tail
  `∑_{x = kₙ}^{min(n, K)} C(K, x) C(N - K, n - x) / C(N, n)`, given by main's
  `Domains.Biology.Omics.MinimumHypergeometric.hypergeometricUpperTail`.
* `pathwayPValue`, `optimalPrefixLength`, `candidateGenes`: the reported `P_pathway`, `G` and
  candidate genes.

## References

* [M. Paczkowska, J. Barenboim, N. Sintupisut et al., *Integrative pathway enrichment analysis
  of multivariate omics data* (Methods, "ActivePathways", ranked hypergeometric test
  equation)][paczkowska2020integrative] (not read; unverified)
-/

@[expose] public section

namespace Domains.Biology.Omics.RankedHypergeometric

variable {Gene : Type*} [DecidableEq Gene]

/-- **Pathway genes among the top `n`.** For a pathway `S`, a background universe `U` containing
it and a candidate list `l` of distinct genes of `U` ranked by decreasing significance, `kₙ` is
the number of pathway genes among the first `n` genes of `l`. The hypotheses on `U`, `S` and `l`
record the page's setting; the count does not use them.

Source: as defined on the repository page `ranked-hypergeometric-enrichment-test.md` in
`graph/roadmap/Biology/bioinformatics/statistical-models-of-genomic-data/` (subfolder
`allelic-imbalance-overdispersion/sequencing-and-omics-statistics/integrative-pathway-enrichment/`),
which credits
[M. Paczkowska, J. Barenboim, N. Sintupisut et al., *Integrative pathway enrichment analysis of
multivariate omics data* (Methods, "ActivePathways", ranked hypergeometric test
equation)][paczkowska2020integrative] (not read; unverified). -/
def prefixPathwayCount (U S : Finset Gene) (l : List Gene) (_hS : S ⊆ U) (_hl : l.Nodup)
    (_hlU : ∀ g ∈ l, g ∈ U) (n : ℕ) : ℕ :=
  ((l.take n).filter (· ∈ S)).length

/-- **Prefix p-value.** For a background universe `U` of `N` genes, a pathway `S ⊆ U` of `K`
genes and a candidate list `l` of distinct genes of `U` ranked by decreasing significance,
`P(n)` is the hypergeometric upper tail `∑_{x = kₙ}^{min(n, K)} C(K, x) C(N - K, n - x) / C(N, n)`
at the number `kₙ` of pathway genes among the first `n` genes of `l`: the probability of at least
`kₙ` pathway genes in a uniform draw of `n` genes without replacement. It is main's
`Domains.Biology.Omics.MinimumHypergeometric.hypergeometricUpperTail N n K kₙ` (draws before
marked items in that def's order), which equals the displayed sum for `n ≤ N` by
`MinimumHypergeometric.hypergeometricUpperTail_eq`; both are `0` when `kₙ > min(n, K)`. The
hypotheses on `S` and `l` record the page's setting and are only passed on.

Source: as defined on the repository page `ranked-hypergeometric-enrichment-test.md` in
`graph/roadmap/Biology/bioinformatics/statistical-models-of-genomic-data/` (subfolder
`allelic-imbalance-overdispersion/sequencing-and-omics-statistics/integrative-pathway-enrichment/`),
which credits
[M. Paczkowska, J. Barenboim, N. Sintupisut et al., *Integrative pathway enrichment analysis of
multivariate omics data* (Methods, "ActivePathways", ranked hypergeometric test
equation)][paczkowska2020integrative] (not read; unverified). -/
noncomputable def prefixPValue (U S : Finset Gene) (l : List Gene) (hS : S ⊆ U) (hl : l.Nodup)
    (hlU : ∀ g ∈ l, g ∈ U) (n : ℕ) : ℝ :=
  MinimumHypergeometric.hypergeometricUpperTail U.card n S.card
    (prefixPathwayCount U S l hS hl hlU n)

/-- **Ranked hypergeometric test statistic.** For a background universe `U`, a pathway `S ⊆ U`
and a nonempty candidate list `l` of distinct genes of `U` ranked by decreasing significance,
`P_pathway = min_{1 ≤ n ≤ |l|} P(n)`, the strongest enrichment over all prefixes. It is a score
rather than an exactly calibrated p-value. The hypotheses on `S` and `l` record the page's setting
and are only passed on, except that `l ≠ []` makes the minimum exist.

Source: as defined on the repository page `ranked-hypergeometric-enrichment-test.md` in
`graph/roadmap/Biology/bioinformatics/statistical-models-of-genomic-data/` (subfolder
`allelic-imbalance-overdispersion/sequencing-and-omics-statistics/integrative-pathway-enrichment/`),
which credits
[M. Paczkowska, J. Barenboim, N. Sintupisut et al., *Integrative pathway enrichment analysis of
multivariate omics data* (Methods, "ActivePathways", ranked hypergeometric test
equation)][paczkowska2020integrative] (not read; unverified). -/
noncomputable def pathwayPValue (U S : Finset Gene) (l : List Gene) (hS : S ⊆ U) (hl : l.Nodup)
    (hlU : ∀ g ∈ l, g ∈ U) (hl₀ : l ≠ []) : ℝ :=
  (Finset.Icc 1 l.length).inf'
    ⟨1, Finset.mem_Icc.2 ⟨le_rfl, List.length_pos_of_ne_nil hl₀⟩⟩
    (prefixPValue U S l hS hl hlU)

/-- **Optimal prefix length.** For a background universe `U`, a pathway `S ⊆ U` and a nonempty
candidate list `l` of distinct genes of `U` ranked by decreasing significance, `G` is the least
prefix length `1 ≤ n ≤ |l|` with `P(n) = P_pathway`, an `arg min` of the prefix p-values. Taking
the least minimizer when the `arg min` is not unique is introduced here. The hypotheses on `S` and
`l` record the page's setting and are only passed on.

Source: as defined on the repository page `ranked-hypergeometric-enrichment-test.md` in
`graph/roadmap/Biology/bioinformatics/statistical-models-of-genomic-data/` (subfolder
`allelic-imbalance-overdispersion/sequencing-and-omics-statistics/integrative-pathway-enrichment/`),
which credits
[M. Paczkowska, J. Barenboim, N. Sintupisut et al., *Integrative pathway enrichment analysis of
multivariate omics data* (Methods, "ActivePathways", ranked hypergeometric test
equation)][paczkowska2020integrative] (not read; unverified). -/
noncomputable def optimalPrefixLength (U S : Finset Gene) (l : List Gene) (hS : S ⊆ U)
    (hl : l.Nodup) (hlU : ∀ g ∈ l, g ∈ U) (hl₀ : l ≠ []) : ℕ := by
  classical
  exact Nat.find (p := fun n => n ∈ Finset.Icc 1 l.length ∧
      prefixPValue U S l hS hl hlU n = pathwayPValue U S l hS hl hlU hl₀) <| by
    obtain ⟨n, hn, h⟩ := Finset.exists_mem_eq_inf' (s := Finset.Icc 1 l.length)
      ⟨1, Finset.mem_Icc.2 ⟨le_rfl, List.length_pos_of_ne_nil hl₀⟩⟩
      (prefixPValue U S l hS hl hlU)
    exact ⟨n, hn, h.symm⟩

/-- **Candidate genes.** For a background universe `U`, a pathway `S ⊆ U` and a nonempty
candidate list `l` of distinct genes of `U` ranked by decreasing significance, the pathway's
candidate genes are its members among the first `G` genes of `l`, where `G` is the optimal
prefix length. The hypotheses on `S` and `l` record the page's setting and are only passed on.

Source: as defined on the repository page `ranked-hypergeometric-enrichment-test.md` in
`graph/roadmap/Biology/bioinformatics/statistical-models-of-genomic-data/` (subfolder
`allelic-imbalance-overdispersion/sequencing-and-omics-statistics/integrative-pathway-enrichment/`),
which credits
[M. Paczkowska, J. Barenboim, N. Sintupisut et al., *Integrative pathway enrichment analysis of
multivariate omics data* (Methods, "ActivePathways", ranked hypergeometric test
equation)][paczkowska2020integrative] (not read; unverified). -/
noncomputable def candidateGenes (U S : Finset Gene) (l : List Gene) (hS : S ⊆ U) (hl : l.Nodup)
    (hlU : ∀ g ∈ l, g ∈ U) (hl₀ : l ≠ []) : List Gene :=
  (l.take (optimalPrefixLength U S l hS hl hlU hl₀)).filter (· ∈ S)

end Domains.Biology.Omics.RankedHypergeometric
