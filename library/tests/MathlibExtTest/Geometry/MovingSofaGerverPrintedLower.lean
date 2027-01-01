/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MovingSofaGerverPrintedLower

/-!
# Consequence of Gerver's printed lower bound

There exists a sofa whose area exceeds `2.219`.
-/

open MeasureTheory MovingSofa
open scoped ENNReal

namespace MathlibExtTest.Geometry.MovingSofaGerverPrintedLower

example : ∃ K : Set ℂ, IsSofa K ∧ ENNReal.ofReal ((2219 : ℝ) / 1000) < volume K := by
  by_contra! h
  have hupper : optimalArea ≤ ENNReal.ofReal ((2219 : ℝ) / 1000) :=
    iSup_le fun K ↦ iSup_le (h K)
  have hstrict : ENNReal.ofReal ((2219 : ℝ) / 1000) < ENNReal.ofReal ((4439 : ℝ) / 2000) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr (by norm_num)
  exact hstrict.not_ge (MovingSofaWanted.gerver_printed_lower.trans hupper)

end MathlibExtTest.Geometry.MovingSofaGerverPrintedLower
