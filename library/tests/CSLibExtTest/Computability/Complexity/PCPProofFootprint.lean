/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PCPProofFootprint
public meta import CSLibExt.Computability.Complexity.PCPProofFootprint

open ProofFootprint
private def requests (b : Bool) : List Nat := if b then [8,4,8] else [4,4,2]
#guard (used requests).card == 3
#guard answers requests (fun a => a.val == 8) true == [true,false,true]
#guard answers requests (fun a => a.val == 8) false == [false,false,false]
