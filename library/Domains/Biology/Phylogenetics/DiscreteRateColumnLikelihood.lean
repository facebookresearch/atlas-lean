/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.PhylogeographicDiffusion
public import MathlibExt.Probability.Statistics.NestedMixtureLRT
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# Site likelihood under a discrete mixture of rates

A single category determines the generator on the entire tree for one column.
The mean-one convention preserves the scale of the underlying model; it does not
itself normalize the rate matrix.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics

open Cslib.Bioinformatics.Phylogenetics Convexity ProbabilityTheory
open MathlibExt.Probability.Statistics.NestedMixtureLRT (mixtureLik)
open WantedExt.Biology.PhylogeographicDiffusionWanted (NonnegativeLengths)

/-- A discrete-rate site model on a rooted binary tree with leaf labels in `A` and
nonnegative branch lengths. On a finite nonempty state space `S`, the real rate matrix
has nonnegative off-diagonal entries and zero row sums. The root law and the weights
of the `K > 0` categories are nonnegative and each sums to one. All rates are positive
and their weighted mean is one.

Source: ATLAS, *Site likelihoods under discrete rate heterogeneity* (opening paragraph
and displayed formula, for the rate and weight conventions). -/
structure DiscreteRateModel (A S : Type*) [Fintype S] [Nonempty S] (K : ℕ) [NeZero K] where
  /-- Rooted binary tree with branch lengths. -/
  tree : BranchLengthTree A
  /-- Branch lengths may vanish but cannot be negative. -/
  lengths : NonnegativeLengths tree
  /-- Common unscaled generator. -/
  Q : Matrix S S ℝ
  /-- Off-diagonal entries are nonnegative and rows sum to zero. -/
  isRateMatrix : IsRateMatrix Q
  /-- Root probabilities, common to all categories. -/
  root : StdSimplex ℝ S
  /-- Distribution of the category for a site. -/
  category : StdSimplex ℝ (Fin K)
  /-- Rate multiplier for each category. -/
  rate : Fin K → ℝ
  /-- Every multiplier is positive, even for a category of weight zero. -/
  rate_pos : ∀ k, 0 < rate k
  /-- The average rate multiplier is one. -/
  mean_rate : ∑ k, category.weights k * rate k = 1

/-- Likelihood of the column `c : A → S` on a rooted binary tree with leaf labels in `A`
and nonnegative branch lengths. The state space `S` is finite and nonempty, `Q` is a
rate matrix, and the root and category probabilities are nonnegative and separately
sum to one. The `K > 0` positive rates have weighted mean one.

Choose the category independently of the root state. Sum the column likelihoods with
category probabilities as weights, using generator `rate k • Q` throughout the tree
in category `k`. Each uses the same root law and assigns leaf weight one at the
observed state and zero elsewhere.

Source: ATLAS, *Site likelihoods under discrete rate heterogeneity* (opening paragraph
and displayed formula), `BranchLengthTree.columnLik`, `NestedMixtureLRT.mixtureLik`,
`ctmcTransition_smul` and `FelsensteinPruning.likelihood_eq_sum_prune`.
Literature credit from the roadmap: [Z. Yang, *Maximum likelihood phylogenetic estimation
from DNA sequences with variable rates over sites: approximate methods*
(pp. 306–314)][yang1994rates]. -/
noncomputable def DiscreteRateModel.columnLik {A S : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] {K : ℕ} [NeZero K] (M : DiscreteRateModel A S K) (c : A → S) : ℝ :=
  mixtureLik M.category.weights (fun r : ℝ => M.tree.columnLik (r • M.Q) M.root.weights) M.rate c

end Domains.Biology.Phylogenetics
