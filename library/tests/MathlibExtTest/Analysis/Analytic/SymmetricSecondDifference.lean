/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Analytic.SymmetricSecondDifference
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for `MathlibExt.Analysis.Analytic.SymmetricSecondDifference`

* The real exponential: its symmetric second difference at any point is `O(t²)`.
* The absolute value is not analytic at `0`: its symmetric second difference there is `2 |t|`, which
  is not `O(t²)`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Analytic.SymmetricSecondDifference

open Asymptotics Filter
open scoped Topology

example (x : ℝ) :
    (fun t : ℝ => Real.exp (x + t) + Real.exp (x - t) - (2 : ℝ) • Real.exp x) =O[𝓝 0]
      fun t => t ^ 2 :=
  (analyticAt_rexp (x := x)).isBigO_symmetricSecondDifference

/-- The absolute value is not analytic at `0`. -/
lemma not_analyticAt_abs : ¬ AnalyticAt ℝ (fun t : ℝ => |t|) 0 := by
  intro h
  obtain ⟨c, hc⟩ := h.isBigO_symmetricSecondDifference.bound
  have hc' := hc.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨t, ht, hpos⟩ := (hc'.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * (|c| + 1)) by
    positivity))).exists
  obtain ⟨ht0, ht1⟩ := hpos
  simp only [zero_add, zero_sub, abs_neg, abs_zero, smul_zero, sub_zero, Real.norm_eq_abs,
    abs_of_pos ht0] at ht
  rw [abs_of_pos (by positivity : (0 : ℝ) < t + t), abs_of_pos (by positivity : (0 : ℝ) < t ^ 2)]
    at ht
  have hc1 : c ≤ |c| := le_abs_self c
  have h1 : t * (2 * (|c| + 1)) < 1 := by
    rwa [lt_div_iff₀ (by positivity)] at ht1
  nlinarith [abs_nonneg c]

end MathlibExtTest.Analysis.Analytic.SymmetricSecondDifference
