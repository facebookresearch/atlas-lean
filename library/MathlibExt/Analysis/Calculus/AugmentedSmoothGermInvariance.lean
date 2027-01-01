/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.ContDiffTaylorAlgebra.Remainder
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Germ invariance of augmented smooth algebra maps

Multiplication by a smooth cutoff supported where two functions agree makes their products
identical. If the image of the cutoff is a unit, the two functions have the same image.
-/

public section

open Filter
open scoped Topology

namespace ContDiffTaylor

/-- Let `φ` be an algebra homomorphism on globally smooth real-valued functions on a
real normed space `E` admitting smooth bumps. Suppose its augmentation `ε` is evaluation at `x`.
If every element of augmentation one is a unit, then `φ` takes equal
values on functions having the same germ at `x`. A smooth cutoff of value one at `x` makes the
products equal, and its image under `φ` is a unit that can be cancelled. -/
theorem algHom_eq_of_eventuallyEq {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
    [Semiring W] [Algebra ℝ W] (ε : W →ₐ[ℝ] ℝ) (hunit : ∀ w, ε w = 1 → IsUnit w)
    (φ : smoothFunctions E →ₐ[ℝ] W) {x : E} (hbase : ∀ q, ε (φ q) = q.val x)
    {f g : smoothFunctions E} (h : f.val =ᶠ[𝓝 x] g.val) : φ f = φ g := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h
  let cutoff : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let q : smoothFunctions E := ⟨cutoff, cutoff.contDiff⟩
  have hmul : f * q = g * q := by
    apply Subtype.ext
    funext y
    change f.val y * cutoff y = g.val y * cutoff y
    by_cases hy : y ∈ Metric.ball x r
    · rw [show f.val y = g.val y from hball hy]
    · have hdist : r ≤ dist y x := le_of_not_gt (fun hlt ↦ hy (Metric.mem_ball.mpr hlt))
      have hzero : cutoff y = 0 := cutoff.zero_of_le_dist
        (show r / 2 ≤ dist y x from (half_lt_self hr).le.trans hdist)
      rw [hzero, mul_zero, mul_zero]
  have hq : q.val x = 1 := cutoff.eventuallyEq_one.eq_of_nhds
  have hφq : IsUnit (φ q) := hunit (φ q) ((hbase q).trans hq)
  apply hφq.mul_right_cancel
  simpa only [map_mul] using congrArg φ hmul

end ContDiffTaylor
