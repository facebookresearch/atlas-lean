/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MetabelianWeakMinNormalDefs

open MathlibExt.GroupTheory.MetabelianWeakMinNormalKourovka6Problem12Wanted

/-- A chain in a finite group already has finite index at the first step. -/
example (G : Type) [Group G] [Finite G] : HasWeakMinNormal G := by
  intro N _ _
  exact ⟨0, Subgroup.index_ne_zero_of_finite⟩
