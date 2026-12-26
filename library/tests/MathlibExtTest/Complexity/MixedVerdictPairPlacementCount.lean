/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.MixedVerdictPairPlacementCount
public meta import MathlibExt.Complexity.MixedVerdictPairPlacementCount

open PairPlacements
#guard (mixed (({0,1},{1,2}) : Layout 3)).card == 2
example : ((Finset.univ : Finset (Layout 3)).filter
    (fun v => (mixed v).card=1 ∧ (v.1 ∩ v.2).card=1)).card=12 := by decide
example : ¬∃ v : Layout 3,(mixed v).card=2 ∧ v.1.card+v.2.card=3 := by
  rw [feasible 3 3 2 (by decide)]; decide
