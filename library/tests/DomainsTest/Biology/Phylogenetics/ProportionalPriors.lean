/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.ProportionalPriors

/-! # Tests for proportional species-delimitation priors -/

namespace DomainsTest.Biology.Phylogenetics.ProportionalPriors

open MathlibExt.Biology.Phylogenetics.TreeCount
open WantedExt.Biology.ProportionalPriorsWanted
open Finset

private def balanced : PlaneTree (Fin 4) :=
  .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))

-- No child can be resolved without its parent.
example : ¬ AncestorClosed balanced {{0, 1}} := by unfold AncestorClosed; decide +kernel

example : collapse ∅ balanced = .leaf univ := by decide +kernel

example : AncestorClosed balanced {univ, {0, 1}} ∧
    collapse {univ, {0, 1}} balanced = .node (.node (.leaf {0}) (.leaf {1})) (.leaf {2, 3}) := by
  unfold AncestorClosed
  decide +kernel

-- At four populations the two priors first give different probabilities for full resolution.
example : speciesProbability 1 4 4 < speciesProbability 0 4 4 := by
  obtain ⟨_, _, _, _, h₀, h₁, _⟩ := speciesCount_prior_probabilities
  have e₀ := congrArg (fun xs : List ℚ => xs[3]?) h₀
  have e₁ := congrArg (fun xs : List ℚ => xs[3]?) h₁
  norm_num [probabilityVector, List.range_succ] at e₀ e₁
  rw [e₀, e₁]
  norm_num

end DomainsTest.Biology.Phylogenetics.ProportionalPriors
