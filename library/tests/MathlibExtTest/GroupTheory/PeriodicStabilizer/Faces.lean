/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Faces

/-! A square has no dart that returns after two face steps. -/

open Equiv Equiv.Perm MathlibExt.GroupTheory.PeriodicStabilizer

example {G H D : Type} [Group G] [Group H] {j : Bool → H →* G}
    {S : Bool → G → G → G → G → Prop} {F : Perm D} {s : Finset D} {a : D}
    {t : D → Bool} {w r : D → G} {g : D → H} (h : Squares j S s F t w r g)
    (ha : a ∈ s) : F (F a) ≠ a :=
  fun e => (h.cycle a ha).nodup.notMem (by simp [e])
