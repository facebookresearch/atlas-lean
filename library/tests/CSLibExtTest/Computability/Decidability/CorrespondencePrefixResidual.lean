/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.CorrespondencePrefixResidual
public meta import CSLibExt.Computability.Decidability.CorrespondencePrefixResidual

open DominoResidual
#guard cancel [0,1,1] [0,1] == some ([1],[])
#guard feed (some ([],[])) [([1,0],[1]),([],[0])] == some ([],[])
#guard feed (some ([],[])) [([1],[0]),([0],[1])] == none
