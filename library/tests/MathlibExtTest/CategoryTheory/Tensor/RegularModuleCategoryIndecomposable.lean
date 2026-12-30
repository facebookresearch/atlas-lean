/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Tensor.RegularModuleCategoryIndecomposable

/-! # Tests for `RegularModuleCategoryIndecomposable` -/

open CategoryTheory MetaMathlibExt WantedExt.Physics

example (F : Type*) [Field F] [_hF : IsAlgClosed F] (C : Type*) [Category* C] [Fusion F C] :
    FusionModule.IsIndecomposable F C C :=
  regularModuleCategory_indecomposable F C
