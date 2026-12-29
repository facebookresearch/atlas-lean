/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.UndercountedFrontierOmission
public meta import MathlibExt.Complexity.UndercountedFrontierOmission

open FrontierOmit
private def row (y : Nat) : Finset Nat := if y=0 then {1,2} else {3}
#guard omitted {0,1} row {0,1} == {1}
#guard omitted {0,1} row {2,3} == ∅
#guard (((Finset.range 4).powersetCard 2).filter (fun s => 1 ∈ omitted {0,1} row s)).card == 3
