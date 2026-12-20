/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BurgessPolyaVinogradovDickmanGeRpowNegMul
import Mathlib.Tactic.NormNum

/-!
# Tests for the explicit Dickman lower bound

The examples exercise the bound above one and its strict positivity consequence.
-/

example {ρ : ℝ → ℝ} (hρ : Real.IsDickmanDeBruijn ρ) :
    (2 : ℝ) ^ (-(1.42 : ℝ) * 2) ≤ ρ 2 :=
  MetaMathlibExt.dickman_ge_rpow_neg_mul hρ (by norm_num)

example {ρ : ℝ → ℝ} (hρ : Real.IsDickmanDeBruijn ρ) :
    (3 / 2 : ℝ) ^ (-(1.42 : ℝ) * (3 / 2)) ≤ ρ (3 / 2) :=
  MetaMathlibExt.dickman_ge_rpow_neg_mul hρ (by norm_num)

example {ρ : ℝ → ℝ} (hρ : Real.IsDickmanDeBruijn ρ) :
    (3 : ℝ) ^ (-(1.42 : ℝ) * 3) ≤ ρ 3 :=
  MetaMathlibExt.dickman_ge_rpow_neg_mul hρ (by norm_num)

example {ρ : ℝ → ℝ} (hρ : Real.IsDickmanDeBruijn ρ) {x : ℝ} (hx : 1 ≤ x) :
    0 < ρ x :=
  (Real.rpow_pos_of_pos (by linarith : 0 < x) _).trans_le
    (MetaMathlibExt.dickman_ge_rpow_neg_mul hρ hx)
