/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.List.OneBlock

/-! A zero between two ones is forbidden; zeros outside the block are harmless. -/

namespace List.OneBlock.Tests

example : Block (· = true) [false,true,true,false] := by simp [Block,Initial]
example : ¬Block (· = true) [true,false,true] := by simp [Block,Initial]

end List.OneBlock.Tests
