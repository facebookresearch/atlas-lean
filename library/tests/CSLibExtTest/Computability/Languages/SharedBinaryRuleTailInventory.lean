/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.SharedBinaryRuleTailInventory
public meta import CSLibExt.Computability.Languages.SharedBinaryRuleTailInventory

open RuleTails
#guard (keys [[1,2,3,4],[5,2,3,4]]).card == 2
#guard expand (keys [[1,2,3,4],[5,2,3,4]]) [2,3,4] == some [2,3,4]
#guard expand (∅ : Finset (List Nat)) [3,4] == none
