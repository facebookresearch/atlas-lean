/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.RightIteratedRestrictedWreath

/-!
# Tests for right-iterated restricted wreath products

The defining equations for two and three groups, through the public equation lemmas.
-/

open CategoryTheory MathlibExt.GroupTheory MathlibExt.GroupTheory.KourovkaNotebookShared

/-- For two groups, the right-iterated restricted wreath product is `A₂ ≀ A₁`. -/
example (A₁ A₂ : GrpCat.{0}) :
    rightIteratedRestrictedWreath 0 ![A₁, A₂] = GrpCat.of (restrictedWreath A₂ A₁) := by
  rw [rightIteratedRestrictedWreath_zero]
  rfl

/-- For three groups, the right-iterated restricted wreath product is `A₃ ≀ (A₂ ≀ A₁)`. -/
example (A₁ A₂ A₃ : GrpCat.{0}) :
    rightIteratedRestrictedWreath 1 ![A₁, A₂, A₃] =
      GrpCat.of (restrictedWreath A₃ (GrpCat.of (restrictedWreath A₂ A₁))) := by
  rw [rightIteratedRestrictedWreath_succ, rightIteratedRestrictedWreath_zero]
  rfl
