/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.FiniteIndexModels

/-! The branching subgroup, the product with the trivial subgroup, and the direct cube have
models. -/

open MathlibExt.GroupTheory.BinaryBranchShift

example : Model branch := (embeds_subtype branch).model_iff.mpr model_binary

example : Model (Γ × (⊥ : Subgroup Γ)) := model_binary.prod (Or.inl inferInstance)

example : Model (Γ × (Γ × Γ)) := model_binary.prod model_square
