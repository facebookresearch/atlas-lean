/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.BinaryParseLiveSlotCensus
public meta import CSLibExt.Computability.Languages.BinaryParseLiveSlotCensus

open ParseSlots TreeFrontier.Shape
private def t := fork leaf (fork leaf leaf)
#guard slots t == 2
#guard ways t 2 == 2
#guard ways t 3 == 4
#guard ways leaf 0 == 0
