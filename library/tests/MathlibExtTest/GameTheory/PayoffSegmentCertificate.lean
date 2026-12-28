/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PayoffSegmentCertificate
import Mathlib.Tactic

open MathlibExt.GameTheory.PayoffSegmentCertificate

example : ¬∃ t : ℝ, gain 1 (-1) t ≤ 0 ∧ gain (-1) 3 t ≤ 0 := by
  rintro ⟨t, h, k⟩; dsimp [gain] at h k; linarith
