/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.PrefixTapeShift
public meta import CSLibExt.Computability.Machines.PrefixTapeShift

open PrefixTapeShift
#guard tick (.copying [false] [] [true,false]) == .copying [true] [false] [false]
#guard run 2 (.copying [false] [] [true,false]) == .copying [false] [true,false] []
#guard run 3 (.copying [false] [] [true,false]) == .stopped [false,true,false]
#guard run 2 (.copying [2,3] [] []) == .stopped [3,2]
#guard run 1 (.copying ([] : List Nat) [] []) == .stopped []
example (p w : List Nat) := shift p w
