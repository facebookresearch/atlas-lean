/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Convex.Semiconcave
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for local semiconcavity

A concave function (`-x²` on `ℝ`) and the squared Euclidean norm, which is convex and not
concave, are locally semiconcave everywhere, and local semiconcavity passes to subsets. The
absolute value is not locally semiconcave on `ℝ`: its kink at `0` cannot be absorbed by any
multiple of `x²` on `[-1, 1]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Convex.Semiconcave

open MathlibExt.Analysis.Convex.Semiconcave Set

/-- A concave function, `-x²` on `ℝ`, is locally semiconcave everywhere. -/
example : LocallySemiconcaveOn (fun x : ℝ => -x ^ 2) univ :=
  (even_two.convexOn_pow).neg.locallySemiconcaveOn

/-- The squared Euclidean norm on `ℝ³`, which is not concave, is locally semiconcave
everywhere. -/
example : LocallySemiconcaveOn (fun z : EuclideanSpace ℝ (Fin 3) => ‖z‖ ^ 2) univ :=
  locallySemiconcaveOn_norm_sq univ

/-- Local semiconcavity on `ℝ` passes to the open half-line `(0, ∞)`. -/
example : LocallySemiconcaveOn (fun x : ℝ => -x ^ 2) (Ioi 0) :=
  (even_two.convexOn_pow).neg.locallySemiconcaveOn.mono (subset_univ _)

/-- The absolute value is not locally semiconcave on `ℝ`: on `K = [-1, 1]`, concavity of
`|x| - (L / 2) x²` at the midpoint `0` of `-h` and `h` would give `h ≤ L h² / 2`, which fails for
`h = 1 / (|L| + 1)`. -/
example : ¬ LocallySemiconcaveOn (fun x : ℝ => |x|) univ := by
  intro h
  obtain ⟨L, hL⟩ := h (Icc (-1) 1) (subset_univ _) (convex_Icc _ _) isCompact_Icc
  set r : ℝ := 1 / (|L| + 1) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one (by positivity)]
    linarith [abs_nonneg L]
  have hmem : ∀ s : ℝ, |s| ≤ 1 → s ∈ Icc (-1 : ℝ) 1 := fun s hs => abs_le.1 hs
  have key := hL.2 (hmem (-r) (by rw [abs_neg, abs_of_pos hr0]; exact hr1))
    (hmem r (by rw [abs_of_pos hr0]; exact hr1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, abs_neg, abs_of_pos hr0, norm_neg, Real.norm_eq_abs] at key
  have h0 : (1 / 2 : ℝ) * -r + 1 / 2 * r = 0 := by ring
  rw [h0] at key
  simp only [abs_zero] at key
  have hLr : L * r < 1 := by
    have : |L| * r < 1 := by
      rw [hr, mul_one_div, div_lt_one (by positivity)]
      linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_abs_self L) hr0.le) this
  nlinarith [sq_nonneg r]

end MathlibExtTest.Analysis.Convex.Semiconcave
