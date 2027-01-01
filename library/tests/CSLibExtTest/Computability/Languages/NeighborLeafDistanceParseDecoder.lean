/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.NeighborLeafDistanceParseDecoder
public meta import CSLibExt.Computability.Languages.NeighborLeafDistanceParseDecoder

open CherryGap
private def pair := AnchorClade.Tree.fork .tip .tip
#guard gaps (.fork pair .tip) == [2,3]
#guard gaps (.fork .tip pair) == [3,2]
