/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.UniformDiscrepancy

open Real Filter MathlibExt.NumberTheory.PrimeClosure

example {w b : ℕ} (hw : 1 ≤ w) (hb : Reduced (primorial w) b) :
    ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, j ≤ N →
      ‖discrepancy (primorial w) b N ((j : ℝ) / N)‖ ≤ 2 / (w : ℝ) * N := by
  filter_upwards [uniform_discrepancy hw hb, eventually_gt_atTop 0] with N hn hp j hj
  exact hn _ ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hj)⟩
