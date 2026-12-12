/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TwoPairTapeMomentLocalization
public meta import CSLibExt.Computability.Machines.TwoPairTapeMomentLocalization

open PairMoment
#guard score 4 {0,3} 2 == score 4 {1,2} 2
#guard score 4 {0,3} 3 != score 4 {1,2} 3
