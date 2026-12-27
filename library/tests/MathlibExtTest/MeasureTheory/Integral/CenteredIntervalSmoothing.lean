/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Integral.CenteredIntervalSmoothing
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Set Filter RealAnalysis
open scoped Topology

-- At the leftmost center nothing is assumed about values outside the original interval.
example (f : ℝ → ℝ) (hf : EqOn f id (Icc 0 4)) :
    HasDerivWithinAt (fun x : ℝ => ⨍ t in x - 1..x + 1, f t) 1 (Icc 1 3) 1 := by
  have hc := continuous_id.continuousOn.congr hf
  have h := hasDerivWithinAt_centered_intervalAverage (a := 0) (b := 4) (r := 1) (x := 1)
    hc (by norm_num) (by norm_num [mem_Icc])
  norm_num at h
  simpa [hf (show (2 : ℝ) ∈ Icc 0 4 by norm_num [mem_Icc]),
    hf (show (0 : ℝ) ∈ Icc 0 4 by norm_num [mem_Icc])] using h

-- For the cubic, derivative recovery at 1 yields the number 3.
example : Tendsto (fun r : ℝ => deriv (fun x : ℝ => ⨍ t in x - r..x + r, t ^ 3) 1)
    (𝓝[>] 0) (𝓝 3) := by
  apply tendsto_deriv_centered_intervalAverage (a := 0) (b := 2)
    (continuous_pow 3).continuousOn (by norm_num [mem_Ioo])
  simpa using (hasDerivAt_pow 3 (1 : ℝ))

-- The converse fails: every positive-radius average has derivative zero at the cusp.
example (r : ℝ) (hr : 0 < r) :
    deriv (fun x : ℝ => ⨍ t in x - r..x + r, |t|) 0 = 0 ∧
      ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  have h := hasDerivWithinAt_centered_intervalAverage (a := -2 * r) (b := 2 * r) (x := 0)
    continuous_abs.continuousOn hr (by constructor <;> linarith)
  have hd := (h.hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))).deriv
  exact ⟨by simpa using hd, not_differentiableAt_abs_zero⟩

-- The quadratic and linear regions, and the point where they meet.
example : (⨍ t in (1/2 : ℝ) - 1..1/2 + 1, |t|) = 5/8 ∧
    (⨍ t in (-2 : ℝ) - 1..-2 + 1, |t|) = 2 ∧ (⨍ t in (1 : ℝ) - 1..1 + 1, |t|) = 1 := by
  simp only [centered_intervalAverage_abs _ (show (0 : ℝ) < 1 by norm_num)]
  norm_num
