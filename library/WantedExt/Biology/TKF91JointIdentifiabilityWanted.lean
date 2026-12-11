/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.TKF91JointIdentifiability

/-! # Joint identifiability of a binary TKF91 tree and its ancestral word -/

@[expose] public section

namespace TKF91

/-- **Identifiability of the rooted phylogeny from length pairs.** Compare two rooted binary
metric trees on the same `n ≥ 2` labelled leaves. Both have strictly positive edge lengths,
nonempty (possibly different) initial lengths, and positive, unequal birth and death rates
within each model. Equality of the length-pair laws for every ordered pair of leaves
(including the diagonal) determines the same hierarchy of labelled clades and all incoming
edge lengths in units of the respective deletion rate. Neither an ultrametric tree nor
known base frequencies, indel rates, or root length are required.

Hypotheses: `n ≥ 2`, both initial lengths nonzero, both trees binary with positive edge lengths,
both rate pairs positive and off the diagonal, and all ordered leaf-pair laws equal.

Sources: Xue, Legried and Fan, arXiv:2410.09620v2, Theorems 1 and 5 and equation (25);
Journal of Computational Biology (2026), https://doi.org/10.1177/15578666261504447. -/
theorem_wanted phylogeny_identifiable {n : ℕ} (hn : 2 ≤ n) (T T' : MetricPhylogeny n)
    {M M' : ℕ} (hM : M ≠ 0) (hM' : M' ≠ 0) {b d b' d' : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hne : b ≠ d) (hb' : 0 < b') (hd' : 0 < d') (hne' : b' ≠ d')
    (h : ∀ u v, T.leafPair b d M u v = T'.leafPair b' d' M' u v) :
    T.clades = T'.clades ∧ ∀ C, d * T.edge C = d' * T'.edge C

/-- **Identifiability of the ancestral word and substitution rate.** Compare two nonempty
binary roots at positive leaf times, with positive substitution, insertion and deletion
rates and unequal insertion/deletion rates in each model. If the zero frequency is the
same known `p ∈ (0,1)` and the entire single-leaf word laws coincide, then the ordered root
words coincide and so do the substitution rates times the respective leaf depths.
`decodeLength_wordProb` gives both scaled indel rates without knowing `p`.

Hypotheses: both root words nonempty, all six rates and both leaf times positive, each birth
rate distinct from its deletion rate, common `0 < p < 1`, and identical single-leaf laws.

Sources: Xue, Legried and Fan, arXiv:2410.09620v2, Theorems 1, 3 and 4;
Journal of Computational Biology (2026), https://doi.org/10.1177/15578666261504447. -/
theorem_wanted ancestral_word_identifiable {b d ν t b' d' ν' t' p : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hν : 0 < ν) (ht : 0 < t) (hne : b ≠ d)
    (hb' : 0 < b') (hd' : 0 < d') (hν' : 0 < ν') (ht' : 0 < t') (hne' : b' ≠ d')
    (hp : p ∈ Set.Ioo 0 1) {x y : List Bool} (hx : x ≠ []) (hy : y ≠ [])
    (h : wordProb b d ν p t x = wordProb b' d' ν' p t' y) : x = y ∧ ν * t = ν' * t'

end TKF91
