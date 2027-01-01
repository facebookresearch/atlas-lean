/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Basic

/-!
# Separating wedges by three affine inequalities

Three affine functionals can exclude each of the three possible middle points of a collinear
triple. The inequalities for the third set persist on its entire convex hull.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem not_between_of_separator (f : E →ᵃ[ℝ] ℝ) {x y z : E}
    (hx : f x < 0) (hy : 0 ≤ f y) (hz : f z < 0) : ¬ Wbtw ℝ x y z :=
  fun h ↦ hy.not_gt (((convex_Iio (𝕜 := ℝ) 0).affine_preimage f).segment_subset hx hz
    h.mem_segment)

/-- **Three affine separators exclude a common line.** Let $f,g,h$ be affine real functionals
on a real vector space. Suppose their signs at $x$ are $(-,+,+)$, at $y$ are $(-,-,-)$, and at
every point of a set $S$ are $(+,-,+)$, with all signs strict. Then for every $z$ in the convex
hull of $S$, the three points $x,y,z$ are not collinear. -/
public theorem not_collinear_of_three_separators (f g h : E →ᵃ[ℝ] ℝ) {x y : E} {S : Set E}
    (hx : f x < 0 ∧ 0 < g x ∧ 0 < h x) (hy : f y < 0 ∧ g y < 0 ∧ h y < 0)
    (hS : ∀ a ∈ S, 0 < f a ∧ g a < 0 ∧ 0 < h a) {z : E} (hz : z ∈ convexHull ℝ S) :
    ¬ Collinear ℝ ({x, y, z} : Set E) := by
  have hf : 0 < f z := convexHull_min (fun a ha ↦ (hS a ha).1)
    ((convex_Ioi (𝕜 := ℝ) 0).affine_preimage f) hz
  have hg : g z < 0 := convexHull_min (fun a ha ↦ (hS a ha).2.1)
    ((convex_Iio (𝕜 := ℝ) 0).affine_preimage g) hz
  have hh : 0 < h z := convexHull_min (fun a ha ↦ (hS a ha).2.2)
    ((convex_Ioi (𝕜 := ℝ) 0).affine_preimage h) hz
  intro hc
  rcases hc.wbtw_or_wbtw_or_wbtw with hxyz | hyzx | hzxy
  · exact not_between_of_separator (-h) (by simpa using hx.2.2)
      (by simpa using hy.2.2.le) (by simpa using hh) hxyz
  · exact not_between_of_separator f hy.1 hf.le hx.1 hyzx
  · exact not_between_of_separator g hg hx.2.1.le hy.2.1 hzxy

end MathlibExt.Combinatorics.ConvexPosition3D
