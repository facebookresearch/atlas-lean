/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamSQ.Splicing

/-! # Origin and a full period of a spliced line -/

open MathlibExt.GroupTheory.AmalgamSQ

variable {V G : Type*} [Group G] [MulAction G V] {T : Tree V} {L : ℤ} {e : Bool}
    {D : Model T G L} {P : D.Pattern e} (F : P.Frame)

example : F.path 0 = D.path 0 := by
  have := P.gap.strict (show (0 : ℤ) < 0 + 1 by decide)
  rw [F.at_run (i := 0) P.gap.zero.le (by rw [P.gap.zero] at this; exact this),
    P.gap.zero, sub_zero, F.zero, one_smul]

example : F.g 64 • F.path (-1) = F.path (P.gap.start 64 - 1) := by
  rw [F.shift]
  congr 1
  omega
