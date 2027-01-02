/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.DiscreteRateColumnLikelihood
import Mathlib.Tactic.NormNum

open Cslib.Bioinformatics.Phylogenetics FelsensteinPruning Convexity ProbabilityTheory
open Domains.Biology.Phylogenetics MathlibExt.Probability.Statistics.NestedMixtureLRT

variable {A S : Type*} [Fintype S] [Nonempty S] [DecidableEq S] {K : ℕ} [NeZero K]

-- One pruning pass per rate, using the same root law and indicator data.
example (M : DiscreteRateModel A S K) (c : A → S) :
    M.columnLik c = ∑ k, M.category.weights k * ∑ s, M.root.weights s *
      prune (fun a => Pi.single (c a) 1) (M.tree.toTree (M.rate k • M.Q)) s := by
  simp only [DiscreteRateModel.columnLik, mixtureLik, BranchLengthTree.columnLik,
    likelihood_eq_sum_prune]

-- Both branches at a node use the very same rate multiplier.
example (M : DiscreteRateModel A S K) (k : Fin K) (a b : ℝ) (l r : BranchLengthTree A) :
    (BranchLengthTree.node a l b r).toTree (M.rate k • M.Q) =
      .node (ctmcTransition M.Q (M.rate k * a)) (l.toTree (M.rate k • M.Q))
        (ctmcTransition M.Q (M.rate k * b)) (r.toTree (M.rate k • M.Q)) := by
  simp only [BranchLengthTree.toTree, ctmcTransition_smul]

-- For one category the normalizations force both its weight and its rate to be one.
example (M : DiscreteRateModel A S 1) (c : A → S) :
    M.columnLik c = M.tree.columnLik M.Q M.root.weights c := by
  have hw := M.category.weights_apply_eq_one 0
  have hr : M.rate 0 = 1 := by simpa [hw] using M.mean_rate
  simp [DiscreteRateModel.columnLik, mixtureLik, hr]

-- Zero weights and zero lengths are allowed, and a column can have zero likelihood.
private noncomputable def sample : DiscreteRateModel Bool Bool 2 where
  tree := .node 0 (.leaf false) 0 (.leaf true)
  lengths := by simp [WantedExt.Biology.PhylogeographicDiffusionWanted.NonnegativeLengths]
  Q := 0
  isRateMatrix := ⟨by simp, by simp⟩
  root := .single false
  category := .single 0
  rate := fun k => if k = 0 then 1 else 2
  rate_pos := by intro k; split <;> norm_num
  mean_rate := by simp [Fin.sum_univ_two, Finsupp.single_apply]

example : sample.columnLik id = 0 := by
  simp [sample, DiscreteRateModel.columnLik, mixtureLik, Finsupp.single_apply,
    BranchLengthTree.columnLik, likelihood_eq_sum_prune, BranchLengthTree.toTree, prune,
    Matrix.one_apply, Pi.single_apply]
