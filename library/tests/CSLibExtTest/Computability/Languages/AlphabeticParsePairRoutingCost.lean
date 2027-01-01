/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.AlphabeticParsePairRoutingCost
public meta import CSLibExt.Computability.Languages.AlphabeticParsePairRoutingCost

open ParseRoute
private def demand (i j : Nat) := if i=0 ∧ j=1 then 1 else 0
#guard fits 3 demand 3 0 3 2
#guard !(fits 3 demand 3 0 3 1)
#guard !(fits 0 demand 0 0 0 0)
open TreeFrontier.Shape
#guard dist (fork (fork leaf leaf) leaf) 0 0 1 == 2
#guard dist (fork leaf (fork leaf leaf)) 0 0 1 == 3
#guard fits 1 (fun _ _ => 100) 1 0 1 0
