/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import MathlibExt.GroupTheory.NielsenLengths.Shared

/-!
# Number of pairs in the three distinguished labels table
-/

namespace MathlibExt.NielsenLengths.Evaluator.Shared

set_option maxRecDepth 16384 in
-- Read the length across all batches.
example : table.length = 780 := by decide +kernel

example : check reference 28 table = true := verified

end MathlibExt.NielsenLengths.Evaluator.Shared
