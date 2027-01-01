/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Poles

/-! The two images of each twist agree modulo the defining subgroup. -/

open MathlibExt.GroupTheory.PeriodicStabilizer

example {G H : Type} [Group G] [Group H] (j : Bool → H →* G)
    (S : Bool → G → G → G → G → Prop) (a : H) :
    j true a * (j false a)⁻¹ ∈ relations j S :=
  (Relator.two true a).mem
