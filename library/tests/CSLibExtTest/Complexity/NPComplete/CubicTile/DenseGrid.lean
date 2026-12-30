/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.DenseGrid

open MetaMathlibExt.Complexity.NPComplete.CubicTile

-- An unterminated clause and a final isolated bit are discarded by dense decoding.
example : denseGrid [true, false, true] = (1, 1, [true, false]) := rfl

-- By contrast a terminated empty clause gives a cell without a hit.
example : denseGrid [false, false] = (1, 1, [false, false]) := rfl

-- The two completed unit clauses are padded to the same width.
example : denseGrid [true, false, false, false, true, true, false, false] =
    (2, 4, [true, false, false, false, false, false, false, false,
      false, true, false, false, false, false, false, false]) := rfl
