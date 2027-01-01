/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import MathlibExt.GroupTheory.NielsenLengths.Even

/-!
# Number of pairs in the one distinguished label with even signs table
-/

namespace MathlibExt.NielsenLengths.Evaluator.Even

set_option maxRecDepth 16384 in
-- Read the length across all batches.
example : table.length = 276 := by decide +kernel

example : check reference 4 table = true := verified

end MathlibExt.NielsenLengths.Evaluator.Even
