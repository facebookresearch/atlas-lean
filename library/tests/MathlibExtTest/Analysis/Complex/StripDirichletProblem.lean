/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.StripDirichletProblem
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Tests for Dirichlet traces on a horizontal strip

* A constant function solves the problem with that constant as lower and upper data.
* For `b > 0` and constants `g` and `h`, the function `g + (h - g) y / b` solves the problem with
  lower data `g` and upper data `h`.
* The zero function does not solve the problem on the strip of height `1` with lower data `1`.
* The tangential transform of the zero function vanishes.
-/

open Filter Topology Complex MathlibExt.Analysis.Complex

namespace MathlibExtTest.Analysis.Complex.StripDirichletProblem

example (b c : ℝ) : SolvesStripDirichletProblem b (fun _ => c) (fun _ => c) (fun _ => c) :=
  ⟨InnerProductSpace.harmonicOnNhd_const c, fun _ => ⟨tendsto_const_nhds, tendsto_const_nhds⟩⟩

example (b g h : ℝ) (hb : 0 < b) :
    SolvesStripDirichletProblem b (fun _ => g) (fun _ => h)
      (fun z => ((g : ℂ) + (((h - g) / b : ℝ) : ℂ) * (-I * z)).re) := by
  have hcont : Continuous fun z : ℂ => ((g : ℂ) + (((h - g) / b : ℝ) : ℂ) * (-I * z)).re := by
    fun_prop
  refine ⟨fun z _ => ?_, fun x => ⟨?_, ?_⟩⟩
  · exact (by fun_prop : AnalyticAt ℂ (fun z : ℂ => (g : ℂ) + (((h - g) / b : ℝ) : ℂ) * (-I * z))
      z).harmonicAt_re
  · convert tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto (x : ℂ)) using 2
    simp
  · convert tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto ((x : ℂ) + b * I)) using 2
    simp
    field_simp
    ring

example : ¬ SolvesStripDirichletProblem 1 (fun _ => 1) (fun _ => 1) (fun _ => 0) := by
  rintro ⟨-, h⟩
  have hne : (𝓝[{z : ℂ | 0 < z.im ∧ z.im < 1}] ((0 : ℝ) : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro ε hε
    refine ⟨(min ε 1 / 2 : ℝ) * I, ⟨?_, ?_⟩, ?_⟩
    · simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      positivity
    · simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      linarith [min_le_right ε 1]
    · rw [ofReal_zero, dist_zero_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith [min_le_left ε 1, half_lt_self hε]
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds (h 0).1)

example (y ξ : ℝ) : tangentialTransform (fun _ => 0) y ξ = 0 := by
  simp [tangentialTransform]

end MathlibExtTest.Analysis.Complex.StripDirichletProblem
