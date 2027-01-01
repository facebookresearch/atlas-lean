/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.CyclicInversionReportOrderType
public meta import MathlibExt.Combinatorics.Words.CyclicInversionReportOrderType

open RotationOrder
#guard movie [] [3,1,3,2] == [3,1,4,2,3]
#guard movie [] [0,0] == [0,0,0]
#guard movie [] [] == [0]
