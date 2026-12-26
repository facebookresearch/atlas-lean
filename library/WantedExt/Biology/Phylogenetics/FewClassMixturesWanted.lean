/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Biology.ComputationalBiology.ContinuousTimeMarkovTree
public import WantedExt.Biology.RFOptimalRefinementWanted

/-!
# Few-class mixtures on a single phylogenetic tree

A target statement about refinement of the unmixed tree when a mixture on one topology
reproduces its site-pattern distribution.
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics

open Cslib.Bioinformatics.Phylogenetics WantedExt.Biology.RFOptimalRefinementWanted

/-- Let `T₁` and `T₂` be unrooted phylogenetic trees on the same finite set of taxa, not
necessarily binary. In the `κ`-state continuous-time model each class chooses a root with
strictly positive state probabilities and an irreducible generator and nonnegative length
for each edge. Suppose a mixture of `κ - 1` classes on `T₁`, with nonnegative weights
summing to one, has the same site-pattern law as one class on `T₂` with strictly positive
internal edge lengths. Then `T₁` refines `T₂`: it displays every nontrivial split of `T₂`.
The taxon `a` selects the side of each split not containing it. For `κ ≤ 1` there are no
weights satisfying the sum condition.

Source: E. S. Allman, J. A. Rhodes and S. Sullivant, *When do phylogenetic mixture models
mimic other phylogenetic models?*, arXiv:1202.2396 (2012), Results, Theorem 1
(not read; unverified). -/
public theorem_wanted refines_of_fewClassMixture_mem_openModel
    {X : Type} [Fintype X] [DecidableEq X] (κ : ℕ) (T₁ T₂ : PhyloTree X)
    (s : Fin (κ - 1) → ℝ) (p : Fin (κ - 1) → (X → Fin κ) → ℝ) :
    (∀ i, 0 ≤ s i) → ∑ i, s i = 1 →
    (∀ i, p i ∈ continuousTimeLeafModel κ T₁.G (fun x => (T₁.label x).val) false) →
    (∑ i, s i • p i) ∈ continuousTimeLeafModel κ T₂.G (fun x => (T₂.label x).val) true →
    ∀ a : X, Refines a T₁ T₂

end WantedExt.Biology.Phylogenetics
