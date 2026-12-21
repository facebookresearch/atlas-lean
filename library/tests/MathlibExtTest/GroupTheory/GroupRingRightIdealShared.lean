/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupRingRightIdealShared

open MathlibExt.GroupTheory.GroupRingRightIdealShared

-- Each generator `g - 1` with `g ∈ S` lies in the right ideal.
example {G : Type*} [Group G] (S : Set G) (g : G) (hg : g ∈ S) :
    MonoidAlgebra.of ℤ G g - 1 ∈ augmentationRightIdeal S :=
  Submodule.subset_span ⟨g, hg, rfl⟩

-- The empty set generates the zero right ideal.
example {G : Type*} [Group G] : augmentationRightIdeal (∅ : Set G) = ⊥ := by
  rw [augmentationRightIdeal, Set.image_empty, Submodule.span_empty]
