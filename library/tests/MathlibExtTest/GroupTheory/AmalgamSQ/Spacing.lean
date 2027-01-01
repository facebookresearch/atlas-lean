/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamSQ.Spacing

/-! # Spacings across the seam and in different sequences -/

open MathlibExt.GroupTheory.AmalgamSQ

example : copies false (-1) = 1087 ∧ copies false 0 = 1024 := by decide

example {L : ℤ} (s : Spacing L false) (t : Spacing L true) (i j : ℤ) :
    s.start (i + 1) - s.start i ≠ t.start (j + 1) - t.start j := by
  intro h
  cases (s.identify t h).1

example {L : ℤ} (s : Spacing L true) : s.start (-64) = -s.start 64 := by
  have h := s.period (-64)
  rw [show (-64 : ℤ) + 64 = 0 by decide, s.zero] at h
  omega
