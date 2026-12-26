/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SmallCriticalExponent.Transport

open MathlibExt.LocalIncrement Set

example {X G : Type*} [TopologicalSpace X] [Group G] (b : X → G) :
    LocalOn (fun x y => (b x)⁻¹ * b y) univ := by
  intro x _
  exact ⟨b, Filter.Eventually.of_forall fun y => Filter.Eventually.of_forall fun z =>
    (mul_inv_cancel_left _ _).symm⟩
