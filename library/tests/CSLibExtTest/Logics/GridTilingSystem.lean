/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.GridTilingSystem
import Mathlib.Data.Fintype.OfMap

/-! # Tests for grid tiling systems -/

namespace Cslib.Logic

-- The set of tile types may be empty.
example : GridTilingSystem where
  tileTypes := Empty
  horizontal := ∅
  vertical := ∅

example (S : GridTilingSystem) : Fintype S.tileTypes := inferInstance

end Cslib.Logic
