/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SpecialLinearGrowth.Shears

/-! Check the row shear in dimension two, also in characteristic two. -/

open MetaMathlibExt.SpecialLinearGrowth Matrix
open scoped MatrixGroups

example {E : Type*} [Field E] :
    (shear (E := E) false).val false true = 1 := by
  change (1 + offRow false : Matrix Bool Bool E) false true = 1
  simp [offRow]

example {E : Type*} [Field E] :
    blockFrame false (some (some true)) = (shear true : GL Bool E) := rfl
