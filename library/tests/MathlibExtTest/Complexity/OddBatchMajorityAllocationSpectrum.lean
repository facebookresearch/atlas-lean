/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.OddBatchMajorityAllocationSpectrum
public meta import MathlibExt.Complexity.OddBatchMajorityAllocationSpectrum

open VoteBatches
#guard wins 1 [[true,true,false],[true,true,false]] == 2
#guard wins 1 [[true,true,true],[true,false,false]] == 1
#guard wins 0 ([] : List (List Bool)) == 0
