/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SparseCycleProduct.Assembly

namespace MathlibExt.GroupTheory.SparseCycleProduct

example : Built 257 {257} {257} {257} := by
  have hs : PositiveSign {257} := by
    exact Even.neg_one_pow (show Even 258 from ⟨129, rfl⟩)
  apply assemble <;> first | exact hs | simp

example : Built 258 {257, 1} {257, 1} {257, 1} := by
  have hs : PositiveSign {257, 1} := by
    exact Even.neg_one_pow (show Even 258 from ⟨129, rfl⟩)
  apply assemble <;> first | exact hs | simp

end MathlibExt.GroupTheory.SparseCycleProduct
