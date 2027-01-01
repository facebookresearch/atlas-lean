/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Online.MoveToFrontJointCoalescence
public meta import CSLibExt.Algorithms.Lean.Online.MoveToFrontJointCoalescence

open RecencyJoin Cslib.Algorithms.Lean.Online.ListUpdate
#guard onto 3 2 == 6
#guard (histories ({false,true} : Finset Bool) 3).card == 6
#guard mtfFinal [false,true] [false] == mtfFinal [true,false] [false]
example : (Finset.univ.powerset.biUnion (fun S : Finset Bool => (histories S 1).filter
    (fun h => mtfFinal [false,true] h=mtfFinal [true,false] h))).card=2 := by decide
