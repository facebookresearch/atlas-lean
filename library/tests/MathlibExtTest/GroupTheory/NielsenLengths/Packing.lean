/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import MathlibExt.GroupTheory.NielsenLengths.Packing

/-!
# Signed coefficients in a large base

Test distant keys and cancellation. A single carry gives equal codes
when the mass restriction is dropped.
-/

namespace MathlibExt.NielsenLengths.Packing

example (f : ℕ → ℝ) :
    value f [(17,2184), (-3,1), (-13,2184), (2,0)] =
      value f [(2,0), (4,2184), (-3,1)] :=
  equal _ _ (by decide +kernel) (by decide +kernel) f

example : code [(2^96,0)] = code [(1,1)] ∧ ¬ mass [(2^96,0)] + mass [(1,1)] < 2^96 := by
  decide +kernel

end MathlibExt.NielsenLengths.Packing
