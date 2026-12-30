/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.WeightedTransitionScanOrder
public meta import CSLibExt.Computability.Machines.WeightedTransitionScanOrder

open TableOrder
#guard probes 3 [2,3,1] == 2
#guard probes 4 [2,3,1] == 3
#guard cost id [3,2,1] == 10
#guard cost id [1,2,3] == 14
