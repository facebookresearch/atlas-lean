/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import MathlibExt.Analysis.Convex.FirstOrderCondition

/-!
# Convexity and monotonicity of the gradient

On an open convex set in a real Hilbert space, differentiability alone suffices:
the gradient need not be continuous or Lipschitz.
-/

public section

namespace MathlibExt.Analysis.Convex

open FirstOrderCondition Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On an open convex subset of a real Hilbert space, a differentiable function is convex if and
only if its gradient is monotone: each difference of gradients has nonnegative inner product
with the corresponding displacement.

For the converse, the mean value theorem on the segment from `x` to `y` and monotonicity of the
gradient give the supporting inequality at `x`. The first-order criterion then gives convexity.

Source: S. Boyd and L. Vandenberghe, *Convex Optimization* (2004), Exercise 3.11 (the forward
implication in Euclidean space); §3.1.3, equation (3.2) (the first-order criterion).
-/
theorem convexOn_iff_monotone_gradient {s : Set E} {f : E → ℝ} (ho : IsOpen s)
    (hs : Convex ℝ s) (hf : DifferentiableOn ℝ f s) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, 0 ≤ inner ℝ (gradient f x - gradient f y) (x - y) := by
  rw [convexOn_iff_forall_add_fderiv_le ho hs hf]
  constructor
  · intro h x hx y hy
    have hxy := h x hx y hy
    rw [← neg_sub x y, map_neg] at hxy
    rw [inner_sub_left, inner_gradient_left, inner_gradient_left]
    linarith [h y hy x hx]
  · intro h x hx y hy
    obtain ⟨z, hz, hval⟩ := domain_mvt (f' := fderiv ℝ f)
      (fun a ha ↦ ((hf a ha).differentiableAt (ho.mem_nhds ha)).hasFDerivAt.hasFDerivWithinAt)
      hs hx hy
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    -- At the initial endpoint the mean-value identity is already the supporting inequality.
    rcases ht.1.eq_or_lt with ht0 | htpos
    · simp only [← ht0, AffineMap.lineMap_apply_zero] at hval
      linarith
    · have hm := h _ (hs.mapsTo_lineMap hx hy ht) x hx
      rw [show AffineMap.lineMap x y t - x = t • (y - x) from AffineMap.lineMap_vsub_left x y t,
        real_inner_smul_right] at hm
      have hd := nonneg_of_mul_nonneg_right hm htpos
      rw [inner_sub_left, inner_gradient_left, inner_gradient_left] at hd
      linarith

end MathlibExt.Analysis.Convex
