/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.SmallNonplanarSubgraph
import Mathlib.Tactic.NormNum

open MathlibExt.GraphTheory.SmallNonplanarSubgraphErdosProblem1018Wanted

-- Check both the exposed proposition and the order of quantifiers in the proved statement.
example : smallNonplanarSubgraph := smallNonplanarSubgraph_holds

-- The same bound must work for every graph, even at a subquadratic edge threshold.
example : ∃ C : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    (n : ℝ) ^ (3 / 2 : ℝ) ≤ G.edgeSet.ncard →
    ∃ S : Finset (Fin n), S.card ≤ C ∧ ¬ (G.induce (S : Set (Fin n))).IsPlanar := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
  exact smallNonplanarSubgraph_holds (1 / 2) (by norm_num)
