/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Distinguishing
public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.ExistenceOfBatteries

/-!
# Kesten–Stigum phase transition for maximum-likelihood phylogeny inference

`mlSeqLength_kestenStigum` proves Roch and Sly's phase transition for the number of sites that
maximum likelihood needs to reconstruct a regular phylogeny: logarithmic below the Kesten–Stigum
threshold, polynomial above it.

## Proof outline

* The polynomial regime, `solvesWith_pow`: metric-short quartets determine the sides of a tree
  (`sideSet_eq_of_cherryGood`), a quartet test separates two trees that differ on such a quartet,
  and a union bound runs over the regular phylogenies.
* The logarithmic regime reduces, through the blow-up distance, to a test whose errors decay
  exponentially in that distance (`mlSeqLength_kestenStigum_of_test`, with the neighbourhood
  count `blowupCount` and positivity `blowupPos`). Batteries of tests give that test
  (`blowupTest_of_batteries`): they distinguish the two trees (`batteriesDistinguish`, the
  source's Proposition 1), and they exist with size comparable to the blow-up distance
  (`batteriesExist_of_pos`, the source's Proposition 3).

## Derived here

The proof of Proposition 3 follows the outline of the source's Section 5: the colouring of §5.3
with Claim 5.3, the blow-up bound of Claim 5.4, the split at the end of §5.4 into the many-R case
(§5.5) and the large-overlap case (§5.6), and the sparsification of Claims 5.7 and 5.9. The
following steps are derived here:
* in the polynomial regime, whose argument is the source's polynomial bound in §2.3 (a test for
  each wrong phylogeny, compared with maximum likelihood through (4), and a union bound over the
  regular phylogenies): the test, a quartet test on a short distinguishing quartet in place of
  the reconstruction algorithm the source cites, and the existence of such a quartet, through
  metric-short quartets and an induction on cherries;
* in the proof of Proposition 1, the bound on the peeled terms, which replaces the source's
  conditional independence;
* in the blow-up bound, whose strategy and explicit count are the source's Claim 5.4 (charge the
  edges outside the clusters to red and yellow vertices, remove the overlap, and keep the edges
  whose image is a single edge), redone here for this formalization's clusters, each remaining
  edge charged to a red, yellow or root vertex within `2ℓ + 1` levels, with
  `K = 2^(2ℓ+1) + 2ℓ + 8`: counting overlap pairs instead of overlap edges, which avoids the
  source's Claim 5.2 and, with the charging count, gives the bound `2 K (1 + 2 r) + 2 o`, with `r`
  the number of red vertices and `o` the number of overlap pairs; and the proof that the kept
  edges embed: they realize splits (by a pure-clade lemma and a transfer of quartets), and
  medians of matched leaves have isometric images and separate clusters, so that the candidate
  edges outside the overlap have disjoint single-edge image paths;
* in the many-R case, the route to each panel;
* in sparsification, the pull-back of the cut points of `T#` into `T⁰` through Gromov products,
  so that the source's count of removed subtrees at each vertex (Claim 5.9) gives local
  `(ℓ, 5)`-density in `T⁰`;
* in the large-overlap case: the forest count of full vertices, the bound on realizing edges per
  pair, the cyclic pairing of the clusters crossing an edge, and clean witnesses; restricting to
  clean subclusters gives the disjointness of the test subtrees in `T#`;
* with no red vertex and no overlap pair, the two trees have the same leaf distances, and so the
  same splits (a tree metric determines its phylogeny, as the source notes after (8)), proved here
  from the four-point identity.

## References

* [S. Roch and A. Sly, *Phase transition in the sample complexity of likelihood-based phylogeny
  inference*][roch2017phase].
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

set_option linter.unusedVariables false in
/-- **Phase transition in the sample complexity of likelihood-based phylogeny inference
(Roch–Sly, Theorem 1).** Fix a discretization `Δ`, branch-length bounds `f ≤ g` (both
multiples of `Δ`) and an error tolerance `0 < δ < 1`, with `0 < Δ < f < g* := ln √2`
where `g*` is the Kesten–Stigum threshold. For every maximum-likelihood estimator `ΨML`
(a maximizer of the likelihood, that is a minimizer of `negLogLik`, over `𝕐^{(n)}_{f,g}[Δ]`,
ties broken arbitrarily),
`⌈κ * log n⌉₊` i.i.d. sites suffice to solve the reconstruction problem at every leaf
count `n ≥ 2` when `g < g*`, for some constant `κ`, and `n ^ K` sites suffice when
`g ≥ g*`, for some `K : ℕ`. That `f` and `g` are multiples of `Δ` is the source's standing
assumption (Definition 2.2); the source fixes a small `δ > 0`, here `0 < δ < 1`.
Reconstruction success is compared up to unrooted leaf-labelled isomorphism via split
sets.

Source: S. Roch and A. Sly, "Phase transition in the sample complexity of
likelihood-based phylogeny inference", arXiv:1508.01964 (2015), Section 1 (prior bounds,
Steel's conjecture and the Kesten–Stigum threshold), Section 2 (Definitions 2.1–2.4,
equation (2), Theorem 1), Section 2.3 (combinatorial-vs-statistical distance bound,
Lemma 1),
https://doi.org/10.48550/arXiv.1508.01964. Published version: Probability Theory and
Related Fields 169 (2017), 3–62, https://doi.org/10.1007/s00440-017-0793-x.

The hypotheses `hfstar`, `hfΔ` and `hgΔ` are not used by the proof, which needs only
`0 < Δ < f ≤ g`. -/
theorem mlSeqLength_kestenStigum
    (Δ f g δ : ℝ) (hΔ : 0 < Δ) (hf : Δ < f)
    (hfstar : f < kestenStigumThreshold) (hfg : f ≤ g)
    (hfΔ : ∃ kf : ℕ, f = (kf : ℝ) * Δ) (hgΔ : ∃ kg : ℕ, g = (kg : ℝ) * Δ)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (ΨML : ReconMethod) (hML : IsMaxLikelihood ΨML f g Δ) :
    (g < kestenStigumThreshold →
      ∃ κ : ℝ, ∀ n : ℕ, 2 ≤ n →
        SolvesWith ΨML f g Δ δ n ⌈κ * Real.log (n : ℝ)⌉₊) ∧
    (kestenStigumThreshold ≤ g →
      ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n →
        SolvesWith ΨML f g Δ δ n (n ^ K)) := by
  clear hfstar hfΔ hgΔ
  exact mlSeqLength_kestenStigum_of_batteries Δ f g δ hΔ hf hfg hδ hδ1 ΨML hML fun hg =>
    ⟨batteriesDistinguish hΔ hf hfg hg, batteriesExist_of_pos hΔ hf hfg⟩

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
