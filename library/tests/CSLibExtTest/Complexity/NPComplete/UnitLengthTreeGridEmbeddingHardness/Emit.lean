/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingHardness.Emit

open MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.Comb Vertex

open MetaMathlibExt BitstringEncoding ComplexityTheory

example : (parse []).m = 0 := rfl

example : (parse [true, false, true, false, false, true]).bit 0 false 0 = true := rfl

example : (parse [true, false, true, false, false, true]).bit 0 true 0 = false := rfl

example : IsPolyTime (fun w => bitEncode (parse w).tree) := poly_tree
