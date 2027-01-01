/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lines avoiding the positive quadrant

A nonvertical line avoiding the closed positive quadrant is the graph of a function with
nonpositive slope and strictly negative intercept.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set
open scoped Affine

/-- **Signs of a line missing the positive quadrant.** Suppose $(a,b),(c,d)$ have $a<c$ and
their line misses $[0,\infty)^2$. For its slope $s=(d-b)/(c-a)$ one has $s\le0$ and $b-sa<0$.
-/
public theorem slope_intercept_of_misses_quadrant {a b c d : ℝ} (hac : a < c)
    (h : Disjoint (line[ℝ, (a, b), (c, d)] : Set (ℝ × ℝ)) (Ici 0 ×ˢ Ici 0)) :
    let s := (d - b) / (c - a); s ≤ 0 ∧ b - s * a < 0 := by
  intro s
  let B := b - s * a
  have hline (x : ℝ) : (x, s * x + B) ∈ line[ℝ, (a, b), (c, d)] := by
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨(x - a) / (c - a), ?_⟩
    rw [AffineMap.lineMap_apply_module]
    ext <;> simp [s, B] <;> field_simp [sub_ne_zero.mpr hac.ne'] <;> ring
  have hneg (x : ℝ) (hx : 0 ≤ x) : s * x + B < 0 :=
    lt_of_not_ge fun hy ↦ Set.disjoint_left.mp h (hline x) ⟨hx, hy⟩
  have hB : B < 0 := by simpa using hneg 0 le_rfl
  refine ⟨?_, hB⟩
  by_contra! hs
  have hlt := hneg (-B / s) (div_nonneg (neg_nonneg.mpr hB.le) hs.le)
  rw [mul_div_cancel₀ _ hs.ne'] at hlt
  linarith

end MathlibExt.Combinatorics.ConvexPosition3D
