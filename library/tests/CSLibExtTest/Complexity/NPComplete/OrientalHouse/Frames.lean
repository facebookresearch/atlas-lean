/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Frames

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example (P : Plan) (bond) (x : (P.mat bond).White) (h : Tile.index x.val ∉ Set.range P.tileOf) :
    ¬(P.parts bond).active x := mt (P.active bond x).mp h
