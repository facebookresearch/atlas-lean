/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import MathlibExt.Analysis.Complex.RealAnalyticArc

set_option autoImplicit false

open Set
open MathlibExt.Analysis.Complex.ContinuousHolomorphicOffAxesEntireWanted
open MathlibExt.Analysis.HaymanProblem694SourceFormulationWanted
open WantedExt.Analysis.RealAnalyticArcWanted

/-! The relation is not empty: the segment $(0, 1)$ of the real axis is a real-analytic arc, with
the identity chart on the vertical strip $0 < \operatorname{Re} z < 1$, and its two sides are the
upper and lower halves of the strip. -/

theorem realAnalyticArcAndSides_strip :
    realAnalyticArcAndSides.1 (Complex.ofReal '' Ioo 0 1)
      {z ∈ {z : ℂ | 0 < z.re ∧ z.re < 1} | 0 < z.im}
      {z ∈ {z : ℂ | 0 < z.re ∧ z.re < 1} | z.im < 0} := by
  rw [realAnalyticArcAndSides.2]
  refine ⟨{z : ℂ | 0 < z.re ∧ z.re < 1}, 0, 1, id, ?_, zero_lt_one, ?_,
    fun z _ => ⟨ContinuousLinearMap.id ℂ ℂ, hasFDerivAt_id z⟩, injOn_id _,
    (image_id _).symm, (image_id _).symm, (image_id _).symm⟩
  · refine ⟨(isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const), ?_⟩
    exact ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isConnected
      ⟨((1 / 2 : ℝ) : ℂ), by norm_num⟩
  · ext z
    simp only [mem_inter_iff, mem_ofPred_eq, realAxis, mem_image, mem_Ioo]
    constructor
    · rintro ⟨⟨h0, h1⟩, him⟩
      exact ⟨z.re, ⟨h0, h1⟩, Complex.ext (by simp) (by simp [him])⟩
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      simp [h0, h1]
