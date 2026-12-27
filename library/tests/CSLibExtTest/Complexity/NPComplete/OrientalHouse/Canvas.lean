/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Canvas

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

-- A block on the last column belongs to the last patch, not to the margin.
example (P : Plan) : P.InGrid (521 * 1536 * (P.cols : ℤ) - 1, 0) := by
  have := P.height
  have := P.width
  unfold Plan.InGrid
  omega
