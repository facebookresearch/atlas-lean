/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Overlay

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example (P : Plan) (a : P.drawing.Hub) (z : P.Space) : P.tileOf (P.home a) ≠ P.tileOf (.inr z) :=
  fun e => Sum.inl_ne_inr (P.inject e)
