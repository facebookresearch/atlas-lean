/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Global representatives of differentiable germs

A function of class `C^n` on an open neighborhood of a point has a global `C^n`
representative of its germ when the domain admits smooth bump functions.
-/

public section

open Filter
open scoped Topology

/-- On a real normed space admitting smooth bumps, a vector-valued `C^n` function on an
open neighborhood `s` of `x` agrees near `x` with a globally `C^n` function. The order is
`n ∈ ℕ ∪ {∞}` (`n : ℕ∞`), not the analytic order `ω`. -/
theorem ContDiffOn.exists_contDiff_eventuallyEq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} {f : E → F} {s : Set E} {x : E}
    (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (hx : x ∈ s) :
    ∃ g : E → F, ContDiff ℝ n g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  let bump : ContDiffBump x :=
    ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsupp : tsupport bump ⊆ s := by
    rw [bump.tsupport_eq]
    intro y hy
    exact hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt (half_lt_self hr)))
  refine ⟨fun y ↦ bump y • f y, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport bump
    · exact bump.contDiffAt.smul ((hf y (hsupp hy)).contDiffAt (hs.mem_nhds (hsupp hy)))
    · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [hz]
  · filter_upwards [bump.eventuallyEq_one] with y hy
    exact congrArg (· • f y) hy |>.trans (one_smul ℝ (f y))
