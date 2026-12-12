/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.MajorityThreeQueryCost

open StatMech.OSSS.DecisionTree Finset
open scoped BigOperators

open StatMech.OSSS in
-- The uniform-input certificate gives a lower bound of twenty query visits across eight inputs.
example (T : DecisionTree (Fin 3))
    (h : ∀ x, T.eval x = ((x 0 && x 1) || (x 1 && x 2) || (x 2 && x 0))) :
    20 ≤ ∑ x, T.queriesOn x := majority_three_query_costs.2.1 T h

open StatMech.OSSS in
example (b : Bool) (x : Fin 3 → Bool) : (DecisionTree.leaf b).queriesOn x = 0 := rfl
