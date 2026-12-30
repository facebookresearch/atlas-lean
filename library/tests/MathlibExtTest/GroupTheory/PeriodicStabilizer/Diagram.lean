/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Diagram

/-! For a regular right action a fixed vertex has a trivial label. -/

open Equiv Equiv.Perm MathlibExt.GroupTheory.PeriodicStabilizer MulOpposite

example {D G L : Type} [Group G] {F J : Perm D} {s : Finset D} {t : D → Bool}
    {p w : D → G} {v : D → L} {a : D} (h : Diagram s F J t p v w)
    (ha : a ∈ s) (hf : F (J a) = a) : Balanced (F * J) w a := by
  have step := h.step (J a) ((h.partner _).mpr ha)
  rw [hf, h.matchColor a ha] at step
  exact (balanced_fixed (show (F * J) a = a from hf)).mpr
    (mul_left_cancel (step.trans (mul_one (p a)).symm))
