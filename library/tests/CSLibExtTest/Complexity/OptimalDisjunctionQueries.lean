/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.OptimalDisjunctionQueries

open StatMech.OSSS.DecisionTree Finset
open scoped BigOperators

open StatMech StatMech.OSSS

example (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1) : ∃ T : DecisionTree (Fin 2),
    (∀ x : ConfigSpace (Fin 2), T.eval x = decide (∃ i, x i = true)) ∧
      expect (bernoulliWeight p) (fun x => ((T.queried x).card:ℝ)) = (1-(1-p)^2)/p :=
  (optimal_disjunction_queries 2 p hp h1).2
