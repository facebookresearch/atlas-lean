/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SpecialLinearGrowth.ClassMap

/-! The base slot has no connector. In the identity frame its row
reads the diagonal of the variation at an identity tuple. -/

open MetaMathlibExt.SpecialLinearGrowth Matrix
open scoped MatrixGroups

example {I E : Type*} [Fintype I] [DecidableEq I] [Field E]
    (g : I → GL I E) (w : I × I → E) (i : I) :
    classTest 1 1 1 g w (none,i) = w (i,i) := by
  simp [classTest, link]
