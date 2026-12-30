/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Logarithmic and power scales for divisor cutoffs
-/

namespace MathlibExt.NumberTheory.OneModDivisorDensity

open Real Filter
open scoped Topology

/-- **Logarithmic growth.** The logarithms of natural numbers tend to infinity. -/
public theorem log_growth : Tendsto (fun m : ℕ ↦ log m) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- **Logarithms against a power saving.** For $C$ real, $k$ natural and $b>0$, the quantity
$C(\log m)^k\exp(-b\log m)$ tends to zero as the natural number $m$ tends to infinity. -/
public theorem logpow_decay (C : ℝ) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun m : ℕ ↦ C * log m ^ k * exp (-b * log m)) atTop (𝓝 0) := by
  simpa only [Function.comp_apply, rpow_natCast, mul_zero, mul_assoc] using
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) b hb).comp log_growth).const_mul C

/-- **Logarithmic cutoff comparison.** For $C$ real, $k$ natural and $b>0$, eventually
$C(\log m)^k<m^b$ as the natural number $m$ tends to infinity. -/
public theorem logpow_eventually_lt (C : ℝ) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, C * log m ^ k < (m : ℝ) ^ b := by
  filter_upwards [(logpow_decay C k hb).eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    eventually_gt_atTop (0 : ℕ)] with m hl hm
  rw [rpow_def_of_pos (Nat.cast_pos.mpr hm), mul_comm (log m)]
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)] at hl
  exact hl

end MathlibExt.NumberTheory.OneModDivisorDensity
