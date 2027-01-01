/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GcdSumMoments.High.WeightedMoment

open MetaMathlibExt Real
open Complex (I)

example {b : ℝ} (hb : 0 < b) (hb' : b < 1) (he : (1 - b) * 16 = 24 / 7) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Y K : ℝ}, 1 ≤ Y → 0 ≤ K → ∀ f : ℝ → ℂ,
      (∀ t : ℝ, ‖f t‖ ≤ K * (‖riemannZeta (b + t * I)‖ ^ 16 / ‖(b : ℂ) + t * I‖)) →
      ‖∫ t in -Y..Y, f t‖ ≤ K * (B * (1 + log Y) ^ 88) :=
  integral_le_of_norm_le_zeta_moment le_rfl hb hb' (by norm_num; exact he)
