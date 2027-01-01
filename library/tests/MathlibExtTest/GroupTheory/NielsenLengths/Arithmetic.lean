/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import MathlibExt.GroupTheory.NielsenLengths.Arithmetic

/-!
# Summaries with repeated keys and a cut past the end
-/

namespace MathlibExt.NielsenLengths.Packing

example : summary [(1,1), (-1,1), (-7,0)] = (-7,9) := by decide +kernel

example : summary [(-2,0), (3,0)] = ((1,5) : ℤ × ℕ) + (0,0) :=
  split_summary _ 7 _ _ (by decide +kernel) (by decide +kernel)

end MathlibExt.NielsenLengths.Packing
