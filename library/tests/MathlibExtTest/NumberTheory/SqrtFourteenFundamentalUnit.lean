/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SqrtFourteenFundamentalUnit

open MetaMathlibExt

example (a : Pell.Solution₁ 14) (hx : 1 < a.x) (hy : 0 < a.y) : 4 ≤ a.y :=
  pell_fourteen_fundamental.y_le_y hx hy
