/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.GaltonWatsonPatternZeroOne
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # The positive branch of the zero–one law for Galton–Watson tree patterns -/

@[expose] public section

namespace GaltonWatsonPattern

open Filter Topology

/-- Let `p` be a probability distribution on the natural numbers, with mean one, finite second
moment and positive mass at zero. Let `τ` be a finite unrooted tree for which some rooting has
all its out-degrees in the support of `p`. The probability that the Galton–Watson tree of total
size `n` contains `τ` as a complete fringe subtree, ignoring root choice and child order in the
pattern, tends to one as `n` tends to infinity through sizes with positive probability.

Sources: F. Bienvenu and M. Steel, *0–1 laws for pattern occurrences in phylogenetic trees
and networks*, Bull. Math. Biol. 86 (2024), 94, Theorems 10 and 12(ii), Definition 11,
https://doi.org/10.1007/s11538-024-01316-x. -/
public theorem_wanted tendsto_occurrenceProbability_of_realizable {m : ℕ}
    (p : PMF ℕ) (τ : SimpleGraph (Fin m)) (hτ : τ.IsTree)
    (hmean : HasSum (fun d : ℕ => (d : ℝ) * (p d).toReal) 1)
    (hsecond : Summable (fun d : ℕ => (d : ℝ) ^ 2 * (p d).toReal))
    (hzero : p 0 ≠ 0) (hreal : Realizable p τ) :
    Tendsto (occurrenceProbability p τ) (atTop ⊓ 𝓟 {n | 0 < treeMass p n Set.univ}) (𝓝 1)

end GaltonWatsonPattern
