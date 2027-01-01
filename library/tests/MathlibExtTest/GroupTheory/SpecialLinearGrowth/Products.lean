/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SpecialLinearGrowth.Products

/-!
# Two ordered factors
-/

open MetaMathlibExt.SpecialLinearGrowth

example {G : Type*} [Monoid G] (g x : Bool → G) :
    ordered [true, false] g x = g true * x true * (g false * x false) := by
  simp [ordered]
