/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.RationalPhases

open Filter MathlibExt.NumberTheory.PrimeClosure

example {w b : ℕ} (hw : 1 ≤ w) (hb : Reduced (primorial w) b) :
    ∀ᶠ N : ℕ in atTop, ∀ θ : ℝ, |θ| * N ≤ 1 →
      ‖discrepancy (primorial w) b N θ‖ ≤ 2 / (w : ℝ) * N := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast (show 0 < w from hw)
  have he : 1 / (w : ℝ) + 1 / w = 2 / w := by ring
  simpa only [Rat.cast_zero, sub_zero, he] using major_bound hw hb 0 (B := 1) zero_le_one
    (by positivity : (0 : ℝ) < 1 / w)
