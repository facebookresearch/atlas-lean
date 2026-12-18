/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.PlanarConvexHull
import Mathlib.Tactic.NormNum

/-!
# Tests for the convex hull of a finite planar point set

`hullChainTrace` of the chain `(0, 0), (2, 0), (2, 2)` contains the midpoint of its first edge
and misses `(0, 1)`, and a chain of one point traces nothing. `planarConvexHull` applies to the
unit right triangle, three points not on one line, and gives it exactly three hull vertices.
-/

namespace Cslib.Algorithms.Lean.Geometry

-- The midpoint of the first edge lies on the trace of the chain.
example : ((1, 0) : ℝ × ℝ) ∈ hullChainTrace [(0, 0), (2, 0), (2, 2)] := by
  refine ⟨(0, 0), (2, 0), by simp, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext <;> norm_num

-- A point on neither edge is not on the trace.
example : ((0, 1) : ℝ × ℝ) ∉ hullChainTrace [(0, 0), (2, 0), (2, 2)] := by
  rintro ⟨u, v, huv, s, t, hs, ht, hst, he⟩
  simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
    Prod.mk.injEq, List.not_mem_nil, or_false] at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h2 := congrArg Prod.snd he
    norm_num at h2
  · have h1 := congrArg Prod.fst he
    norm_num at h1
    linarith

-- A chain of one point has no edge, so it traces nothing.
example (p : ℝ × ℝ) : hullChainTrace [p] = ∅ := by
  simp [hullChainTrace]

-- The unit right triangle has exactly three hull vertices.
example : (planarHullVertices ([(0, 0), (1, 0), (0, 1)] : List (ℝ × ℝ)).toFinset).card = 3 := by
  have hcard : ([(0, 0), (1, 0), (0, 1)] : List (ℝ × ℝ)).toFinset.card = 3 := by
    rw [List.toFinset_card_of_nodup (by norm_num)]
    rfl
  have hncol : ¬ Collinear ℝ
      (↑([(0, 0), (1, 0), (0, 1)] : List (ℝ × ℝ)).toFinset : Set (ℝ × ℝ)) := by
    rw [collinear_iff_of_mem (p₀ := (0, 0)) (by simp)]
    rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := hv (1, 0) (by simp)
    obtain ⟨q, hq⟩ := hv (0, 1) (by simp)
    have h1 := congrArg Prod.fst hr
    have h2 := congrArg Prod.snd hr
    have h3 := congrArg Prod.fst hq
    have h4 := congrArg Prod.snd hq
    simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, add_zero] at h1 h2 h3 h4
    have : (1 : ℝ) = 0 := by linear_combination h1 + (r * v.1) * h4 - (q * v.1) * h2
    norm_num at this
  obtain ⟨-, -, -, -, -, -, -, -, -, hext, h3, -⟩ := planarConvexHull _ 3 hcard le_rfl hncol
  refine le_antisymm (le_trans (Finset.card_le_card fun x hx => ?_) hcard.le) h3
  -- The hull vertices are the extreme points of the hull, which are input points.
  have hx' : x ∈ (↑(planarHullVertices ([(0, 0), (1, 0), (0, 1)] : List (ℝ × ℝ)).toFinset) :
      Set (ℝ × ℝ)) := hx
  rw [hext] at hx'
  exact extremePoints_convexHull_subset hx'

end Cslib.Algorithms.Lean.Geometry
