/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Rules

/-! With the trivial embedding one can restrict the set of allowed letters. -/

open MathlibExt.GroupTheory.PeriodicStabilizer

example {G H : Type} [Group G] [Group H] {k : H →* G} {U : G → Prop}
    (h : Short k U) (x : G) (hx : U x) : Short k (· = x) :=
  h.map (f := MonoidHom.id G) Function.injective_id (by
    rintro _ rfl
    exact ⟨_, hx, rfl⟩)
