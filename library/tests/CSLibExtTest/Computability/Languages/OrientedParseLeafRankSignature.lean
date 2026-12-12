/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.OrientedParseLeafRankSignature
public meta import CSLibExt.Computability.Languages.OrientedParseLeafRankSignature

open LeafOffsets
private def one := RegisterIslands.Tree.leaf
private def two := RegisterIslands.Tree.fork one one
#guard (ranks [one,one,two]).count 2 == 2
#guard (ranks [two,one,one]).count 2 == 2
#guard (ranks [two,two]).count 1 == 0
