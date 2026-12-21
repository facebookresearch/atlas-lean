/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MultipleZeta.BradleyZhaoDuality

/-! # Tests for Bradley–Zhao duality -/

namespace MetaMathlibExt

-- Truncated subtraction in the definition also covers blocks outside the theorem's domain.
example : bzBlockIndex [(0, 0), (2, 1), (1, 3)] = [1, 3, 2, 1, 1] := rfl

example : bzQMZV [] = bzQMZV [] := bzQMZV_bzBlockIndex_dual [] (by simp)

-- Swapping run lengths can change the depth.
example : bzQMZV [4] = bzQMZV [2, 1, 1] :=
  bzQMZV_bzBlockIndex_dual [(3, 1)] (by decide)

-- Both reversal of the blocks and exchange of the two lengths matter.
example : bzQMZV [3, 1, 4] = bzQMZV [2, 1, 1, 3, 1] :=
  bzQMZV_bzBlockIndex_dual [(2, 2), (3, 1)] (by decide)

end MetaMathlibExt
