/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Pattern

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example (P : Plan) : dilate (64, 0) ∈ Set.range P.tileOf := by
  have e := P.anchor 0 0 P.height P.width
  rw [show Plan.offset 0 0 = 0 by decide, zero_add] at e
  exact e
