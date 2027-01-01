/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import MathlibExt.GroupTheory.NielsenLengths.Codes

/-!
# The empty representative and the first two hints in a packed row
-/

namespace MathlibExt.NielsenLengths.Evaluator

example : representative reference 0 = [] := by decide +kernel
example : reference 2185 = 0 := by decide +kernel

example : unpack 2 80000100040000200420035 = ((42,35),[1000002,2000001]) := by
  decide +kernel

end MathlibExt.NielsenLengths.Evaluator
