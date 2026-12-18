/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.Tree.BranchingAntichain

/-! # A consequence of branching at height `ω₁` -/

open Cardinal MetaMathlibExt

/-- An uncountable chain in a normal `ω₁`-tree forces an uncountable antichain. -/
example {α : Type} [PartialOrder α] [WellFoundedLT α]
    (hT : IsNormalTreeAt ℵ₁ α) {C : Set α} (hc : IsChain (· ≤ ·) C) (hlarge : ℵ₁ ≤ #C) :
    ∃ A : Set α, IsAntichain (· ≤ ·) A ∧ ℵ₁ ≤ #A := by
  by_contra! hsmall
  have hS := hT.1.isSuslinTreeAt_of_splits Cardinal.isRegular_aleph_one hT.2.2.2 hsmall
  exact (hS.1.2 C hc).not_ge hlarge
