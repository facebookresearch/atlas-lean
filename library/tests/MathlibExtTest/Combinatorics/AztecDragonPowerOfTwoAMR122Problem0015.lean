/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AztecDragonPowerOfTwoAMR122Problem0015

open MathlibExt.Combinatorics.AztecDragonPowerOfTwoAMR122Problem0015Wanted

namespace MathlibExtTest.Combinatorics.AztecDragonPowerOfTwoAMR122Problem0015

example : Nat.card {M : (dragonGraph 0).Subgraph // M.IsPerfectMatching} = 1 :=
  aztecDragonCount_holds 0

example : Nat.card {M : (dragonGraph 1).Subgraph // M.IsPerfectMatching} = 4 :=
  aztecDragonCount_holds 1

example : Nat.card {M : (dragonGraph 2).Subgraph // M.IsPerfectMatching} = 64 :=
  aztecDragonCount_holds 2

example : Nat.card {M : (dragonGraph 3).Subgraph // M.IsPerfectMatching} = 4096 :=
  aztecDragonCount_holds 3

end MathlibExtTest.Combinatorics.AztecDragonPowerOfTwoAMR122Problem0015
