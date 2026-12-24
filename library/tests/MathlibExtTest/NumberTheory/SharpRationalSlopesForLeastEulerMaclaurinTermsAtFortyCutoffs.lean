/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SharpRationalSlopesForLeastEulerMaclaurinTermsAtFortyCutoffs

import Mathlib

open MetaMathlibExt

example (a : ℚ) (h : 427 / 136 ≤ a ∧ a < 503 / 160) : ⌊a * 34 + 1 / 4⌋ = 107 := by
  have z := (sharp_rational_slopes_for_least_euler_maclaurin_terms_at_forty_cutoffs.2 a).mpr h
  exact (z 34 (by decide) (by decide)).trans (by decide)
