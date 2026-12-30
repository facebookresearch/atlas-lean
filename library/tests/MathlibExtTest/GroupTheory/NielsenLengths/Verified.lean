/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import MathlibExt.GroupTheory.NielsenLengths.Verified

/-!
# Mass bound for one and two distinguished labels
-/

namespace MathlibExt.NielsenLengths.Evaluator.Verified

example : (Packing.summary terms).2 < 2 ^ 90 := by
  rw [computed]
  decide +kernel

end MathlibExt.NielsenLengths.Evaluator.Verified
