/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.CStarAlgebra.ContinuousMap.CauchyKernel

/-! # Tests for uniform approximation by Cauchy kernels -/

open Filter Topology ZeroAtInfty ZeroAtInftyContinuousMap Complex

-- The sign convention is `x - z`, not `z - x`.
example : cauchyKernel I (by simp) 0 = I :=
  (cauchyKernel_apply I (by simp) 0).trans (by simp)

-- The allowed poles avoid both axes. In particular the limit `I` is not an allowed pole.
example : Dense (Submodule.span ℂ (Set.range fun w : {z : ℂ | z.im ≠ 0 ∧ z.re ≠ 0} =>
    cauchyKernel w w.property.1) : Set C₀(ℝ, ℂ)) := by
  let z (n : ℕ) : ℂ := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + I
  refine dense_span_cauchyKernel (U := {w : ℂ | w.im ≠ 0 ∧ w.re ≠ 0}) (fun _ h => h.1)
    ?_ (z := z) (a := I) (by simp) ?_ ?_ ?_
  · intro w hw
    simpa using hw
  · intro n
    change (z n).im ≠ 0 ∧ (z n).re ≠ 0
    simp only [z, add_im, ofReal_im, zero_add, I_im, add_re, ofReal_re, I_re, add_zero]
    exact ⟨one_ne_zero, by positivity⟩
  · refine Frequently.of_forall fun n h => ?_
    have h' := congrArg Complex.re h
    simp only [z, add_re, ofReal_re, I_re, add_zero] at h'
    exact (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).ne' h'
  · have ht := (continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [z, Function.comp_def] using ht.add_const I
