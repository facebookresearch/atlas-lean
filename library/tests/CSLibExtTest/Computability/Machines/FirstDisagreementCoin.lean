/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.FirstDisagreementCoin
public meta import CSLibExt.Computability.Machines.FirstDisagreementCoin

open PrefixCoin
#guard PrefixCoin.compare [true,false,true] [true,false,false] == (some true,3)
#guard PrefixCoin.compare [false,true] [true,false] == (some false,1)
#guard PrefixCoin.compare [true,false] [true,false] == (none,2)
#guard ((tapes 3).map fun w => (PrefixCoin.compare [true,false,true] w).1).count (some true) == 5
