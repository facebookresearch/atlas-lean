/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Turn

/-! The relative girth test rules out a one-letter identity. -/

open MathlibExt.GroupTheory.PeriodicStabilizer

example {H G : Type} [Group G] [Group H] (j : H →* G) (U : G → Prop) (h : Short j U)
    {x : G} (hx : U x) : x ≠ 1 := by
  intro e
  obtain ⟨a, b, l, k, eq, _⟩ :=
    h Unit (fun _ => x) (fun _ => 1) (fun _ => 1) [()] (by simp) (by decide)
      (fun _ _ => hx) (by simp [e])
  have := congrArg List.length eq
  simp at this
  omega
