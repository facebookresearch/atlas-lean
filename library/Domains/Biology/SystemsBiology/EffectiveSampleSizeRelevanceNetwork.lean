/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Domains.Biology.StatisticalGenetics.EffectiveNumbersCoincide
public import MathlibExt.Probability.Statistics.MultipleTesting.BenjaminiHochberg

/-!
# Effective-sample-size adjusted relevance networks

A relevance network infers transcriptional regulatory edges from a gene expression compendium by
testing every gene-gene correlation and keeping the significant transcription factor–gene pairs.
With dependent experiments, the test of a correlation refers its Fisher transform to a normal law
whose variance uses the effective number of experiments in place of their number.

## Main definitions

* `bhRelevanceNetwork`: the transcription factor–gene edges whose gene pair is rejected by the
  Benjamini–Hochberg procedure, for any values attached to the gene pairs and any level.
* `effectiveSampleSizeAdjustedRelevanceNetwork`: the network for the effective-sample-size adjusted
  p-values of a doubly standardized compendium, with its characterization.

## Main statements

* `mem_bhRelevanceNetwork`: the edges of `bhRelevanceNetwork`.

## Implementation notes

The network is the set of ordered pairs it characterizes, so the characterization holds by
membership in a filter. It uses neither the double standardization of the compendium nor the bounds
on the level, so `effectiveSampleSizeAdjustedRelevanceNetwork` is `bhRelevanceNetwork` for the
gene-pair p-values.

## References

* [E. J. Cosgrove, T. S. Gardner and E. D. Kolaczyk, *On the Choice and Number of Microarrays for
  Transcriptional Regulatory Network Inference* (Methods, Correlation-based TRNI using
  $n_{\mathrm{eff}}$, p. 14, equations (7)–(10) and steps 1–5)][cosgrove2010microarrays]
-/

@[expose] public section

namespace WantedExt.Biology.EffectiveSampleSizeRelevanceNetworkWanted

open ProbabilityTheory (cdf gaussianReal)
open MathlibExt.Probability.Statistics.GaussianGraphicalModel (sampleCov)
open MathlibExt.Probability.Statistics.MultipleTesting (bhRejections)
open WantedExt.Biology.StatisticalGenetics.EffectiveNumbersCoincideWanted
  (DoublyStandardized nEff)

/-- Each unordered pair of distinct genes, represented once by its increasing order. -/
abbrev GenePair (p : ℕ) := {ij : Fin p × Fin p // ij.1 < ij.2}

/-- Two-sided Fisher-test p-value using variance `(nEff X - 3)⁻¹`. For a standardized
matrix the correlation lies in `[-1, 1]`; at either endpoint the infinite Fisher score
is represented by its limiting p-value `0`, without evaluating the real logarithm. -/
noncomputable def genePairPValue {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ)
    (hEff : 3 < nEff X) (ij : GenePair p) : ℝ :=
  let r := sampleCov (fun j i => X i j) ij.val.1 ij.val.2
  let v : NNReal := ⟨(nEff X - 3)⁻¹, (inv_pos.mpr (sub_pos.mpr hEff)).le⟩
  if |r| = 1 then 0 else
    let z := (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))
    2 * (1 - cdf (gaussianReal 0 v) |z|)

/-- **Relevance network from gene-pair values by Benjamini–Hochberg.** Let $p \in \mathbb{N}$, let
$\mathrm{TF}$ be a set of genes among $1, \ldots, p$, let $q$ be a real number, and attach a real
number $P_{ii'}$ to each unordered pair $\{i, i'\}$ of distinct genes. List the $m$ pairs once each,
apply the Benjamini–Hochberg procedure at level $q$ to their values (with $k^*$ the largest
$k \le m$ such that at least $k$ values are at most $q k / m$, reject the pairs whose value is at
most $q k^* / m$), and orient each rejected pair from a transcription factor: the network is the
set of ordered pairs $(i, j)$ with $i \in \mathrm{TF}$ such that $\{i, j\}$ is rejected. A rejected
pair of two transcription factors gives both orientations, and there are no self-edges. No
condition is placed on $q$ or on the values.

Source: introduced here, for step 5 of the algorithm of [E. J. Cosgrove, T. S. Gardner and
E. D. Kolaczyk, *On the Choice and Number of Microarrays for Transcriptional Regulatory Network
Inference* (Methods, Correlation-based TRNI using $n_{\mathrm{eff}}$, p. 14, equations (9) and (10)
and step 5)][cosgrove2010microarrays], which thresholds the effective-sample-size adjusted p-values
with the Benjamini–Hochberg procedure at an FDR level $q$ and reports only transcription
factor–gene interactions. -/
noncomputable def bhRelevanceNetwork {p : ℕ} (TF : Finset (Fin p)) (q : ℝ)
    (P : GenePair p → ℝ) : Finset (Fin p × Fin p) := by
  classical
  exact Finset.univ.filter fun ij => ij.1 ∈ TF ∧
    ∃ k ∈ bhRejections q (fun k => P ((Fintype.equivFin (GenePair p)).symm k)),
      ((Fintype.equivFin (GenePair p)).symm k).val = ij ∨
        ((Fintype.equivFin (GenePair p)).symm k).val = ij.swap

/-- **Edges of the relevance network.** For a set $\mathrm{TF}$ of genes among $1, \ldots, p$, a
real level $q$ and real values $P_{ii'}$ on the unordered pairs of distinct genes, an ordered pair
$(i, j)$ is an edge of the Benjamini–Hochberg relevance network if and only if $i \in \mathrm{TF}$
and the procedure at level $q$, applied to the values of all pairs listed once each, rejects the
pair $\{i, j\}$.

Source: derived here, for step 5 of the algorithm of [E. J. Cosgrove, T. S. Gardner and
E. D. Kolaczyk, *On the Choice and Number of Microarrays for Transcriptional Regulatory Network
Inference* (Methods, Correlation-based TRNI using $n_{\mathrm{eff}}$, p. 14, equations (9) and (10)
and step 5)][cosgrove2010microarrays], which thresholds the effective-sample-size adjusted p-values
with the Benjamini–Hochberg procedure at an FDR level $q$ and reports only transcription
factor–gene interactions. -/
theorem mem_bhRelevanceNetwork {p : ℕ} (TF : Finset (Fin p)) (q : ℝ) (P : GenePair p → ℝ)
    (i j : Fin p) :
    (i, j) ∈ bhRelevanceNetwork TF q P ↔ i ∈ TF ∧
      ∃ k ∈ bhRejections q (fun k => P ((Fintype.equivFin (GenePair p)).symm k)),
        ((Fintype.equivFin (GenePair p)).symm k).val = (i, j) ∨
          ((Fintype.equivFin (GenePair p)).symm k).val = (j, i) := by
  classical
  simp [bhRelevanceNetwork]

-- The construction is `bhRelevanceNetwork` with `mem_bhRelevanceNetwork`, which need neither the
-- double standardization nor the bounds on the level.
set_option linter.unusedVariables false in
/-- **Effective-sample-size-adjusted relevance network.** For a doubly standardized
expression compendium with `nEff X > 3` and `q ∈ [0, 1]`, compute Fisher transforms
`z = (1/2) log ((1+r)/(1-r))` for every unordered gene pair and their two-sided
p-values `2 (1 - F(|z|))`, where `F` is the CDF of `N(0, (nEff X - 3)⁻¹)`.
Perfect correlations use the limiting p-value zero. Apply Benjamini–Hochberg at
level `q` to the full family, then retain transcription-factor–gene edges.

The equivalence with `Fin (Fintype.card (GenePair p))` enumerates every pair exactly
once. An edge is oriented from a transcription factor to the other gene; a rejected
pair of transcription factors gives both orientations. No self-edges are reported,
and an empty pair family gives an empty network. The reference Gaussian is an
approximate calibration, not an asserted sampling law or an unconditional FDR bound.
It replaces the independent-experiment reference variance `(n - 3)⁻¹` by
`(nEff X - 3)⁻¹` to account for dependence between experiments.

Sources: E. J. Cosgrove, T. S. Gardner and E. D. Kolaczyk, "On the choice and number
of microarrays for transcriptional regulatory network inference", BMC Bioinformatics
11 (2010), 454, Eqs. (7)–(10) and algorithm step 5,
https://doi.org/10.1186/1471-2105-11-454; B. Efron, "Are a set of microarrays
independent of each other?", Annals of Applied Statistics 3(3) (2009), 922–942,
https://doi.org/10.1214/09-AOAS236. -/
@[nolint unusedArguments]
public noncomputable def effectiveSampleSizeAdjustedRelevanceNetwork (p n : ℕ)
    (X : Matrix (Fin p) (Fin n) ℝ) (hX : DoublyStandardized X) (hEff : 3 < nEff X)
    (TF : Finset (Fin p)) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    {E : Finset (Fin p × Fin p) //
      let e := (Fintype.equivFin (GenePair p)).symm
      let pv := fun k => genePairPValue X hEff (e k)
      ∀ i j, (i, j) ∈ E ↔ i ∈ TF ∧
        ∃ k ∈ bhRejections q pv, (e k).val = (i, j) ∨ (e k).val = (j, i)} :=
  ⟨bhRelevanceNetwork TF q (genePairPValue X hEff), mem_bhRelevanceNetwork TF q _⟩

end WantedExt.Biology.EffectiveSampleSizeRelevanceNetworkWanted
