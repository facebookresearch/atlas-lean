/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.AmariBumpWidthStability
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.NormNum

/-!
# Tests for the stability criterion for Amari bump widths

The criterion for the Gaussian kernel `exp (-x ^ 2)`, which is continuous, even, integrable and
positive, so that every bump width repels nearby widths. The general form for the constant kernel
`-1`, which is not integrable on the real line, so that the criterion itself does not apply to it:
its primitive is `W(a) = -a`, and the width `2`, where `W(2) + 0 = -2`, attracts nearby widths.
-/

namespace DomainsTest.Biology.Neuroscience.AmariBumpWidthStability

open MeasureTheory
open WantedExt.Biology.Neuroscience.AmariBumpWanted
open Domains.Biology.Neuroscience.AmariBump

-- The Gaussian kernel meets the standing hypotheses on the kernel.
private theorem gaussian_isKernel : IsKernel fun x => Real.exp (-x ^ 2) where
  continuous := by fun_prop
  even x := by rw [neg_sq]
  integrable := by simpa using integrable_exp_neg_mul_sq (b := 1) one_pos

-- Every width of the Gaussian kernel repels nearby widths.
example (s a₀ : ℝ) (ha₀ : 0 < a₀) :
    ∃ δ > 0, ∀ a, 0 < |a - a₀| → |a - a₀| < δ →
      0 < (a - a₀) * (kernelPrimitive (fun x => Real.exp (-x ^ 2)) a + s -
        (kernelPrimitive (fun x => Real.exp (-x ^ 2)) a₀ + s)) :=
  (width_stability gaussian_isKernel ha₀ rfl).2 (Real.exp_pos _)

-- The constant kernel `-1` is not integrable on the real line.
example : ¬ IsKernel fun _ : ℝ => (-1 : ℝ) := fun hw => by
  have : IsFiniteMeasure (volume : Measure ℝ) := by
    simpa [integrable_const_iff] using hw.integrable
  simpa [Real.volume_univ] using measure_lt_top (volume : Measure ℝ) Set.univ

-- The general form still applies to it: the width `2` attracts nearby widths.
example : ∃ δ > 0, ∀ a : ℝ, 0 < |a - 2| → |a - 2| < δ →
    (a - 2) * (kernelPrimitive (fun _ => -1) a + 0 - -2) < 0 :=
  (width_stability_of_continuous continuous_const (by norm_num [kernelPrimitive])).1
    (by norm_num)

end DomainsTest.Biology.Neuroscience.AmariBumpWidthStability
