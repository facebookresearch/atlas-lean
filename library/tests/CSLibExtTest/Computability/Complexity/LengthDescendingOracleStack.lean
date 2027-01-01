/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.LengthDescendingOracleStack
public meta import CSLibExt.Computability.Complexity.LengthDescendingOracleStack

open DescendOracle StatMech.OSSS
private def dir : Nat → DecisionTree Nat
  | 0 => .leaf true
  | n+1 => .node n (.node n (.leaf true) (.leaf false)) (.leaf false)
#guard execute dir (·+1) 4 3 == (true,10)
#guard execute dir (·+1) 1 3 == (false,4)
