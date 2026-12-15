/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.DelaunayExists
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for Delaunay triangulations of planar point sets

The circle through `(0, 0)`, `(2, 0)` and `(0, 2)` has center `(1, 1)` and squared radius `2`:
`(1, 1)` lies inside it, `(2, 2)` on it and `(3, 3)` outside it. The filled triangle contains the
midpoint `(1, 1)` of an edge and misses `(2, 2)`; edges are unordered pairs of distinct vertices.
The circle through `(0, 0)`, `(2, 0)` and `(3, 3)` has center `(1, 2)` and squared radius `5`, so
`(0, 2)` lies inside it, and that triangle is not Delaunay for a set containing `(0, 2)`. Finally,
`exists_delaunayTriangulation` applies to the unit right triangle, and the triangles it gives
cover a point of the triangle and miss a point outside it.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

-- The center `(1, 1)` lies strictly inside the circle through the three vertices.
example : inCircumcircleInterior (0, 0) (2, 0) (0, 2) (1, 1) := by
  refine ⟨(1, 1), √2, by positivity, ?_, ?_, ?_, ?_⟩ <;> norm_num [Real.sq_sqrt]

-- `(3, 3)` lies outside it, and that circle is the only one through the three vertices.
example : ¬ inCircumcircleInterior (0, 0) (2, 0) (0, 2) (3, 3) := by
  rintro ⟨o, r, -, ha, hb, hc, hp⟩
  dsimp only at ha hb hc hp
  have h1 : o.1 = 1 := by linear_combination (ha - hb) / 4
  have h2 : o.2 = 1 := by linear_combination (ha - hc) / 4
  have : (6 : ℝ) < 0 := by linear_combination hp - ha + 6 * h1 + 6 * h2
  norm_num at this

-- `(2, 2)` lies on that circle too.
example : cocircular (0, 0) (2, 0) (0, 2) (2, 2) := by
  refine ⟨(1, 1), √2, by positivity, ?_, ?_, ?_, ?_⟩ <;> norm_num [Real.sq_sqrt]

-- `(3, 3)` does not.
example : ¬ cocircular (0, 0) (2, 0) (0, 2) (3, 3) := by
  rintro ⟨o, r, -, ha, hb, hc, hd⟩
  dsimp only at ha hb hc hd
  have h1 : o.1 = 1 := by linear_combination (ha - hb) / 4
  have h2 : o.2 = 1 := by linear_combination (ha - hc) / 4
  have : (6 : ℝ) = 0 := by linear_combination hd - ha + 6 * h1 + 6 * h2
  norm_num at this

-- The midpoint `(1, 1)` of the edge from `(2, 0)` to `(0, 2)` lies in the filled triangle.
example : ((1, 1) : ℝ × ℝ) ∈ filledTriangle (0, 0) (2, 0) (0, 2) := by
  refine segment_subset_convexHull (x := (2, 0)) (y := (0, 2)) (by simp) (by simp) ?_
  exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩

-- `(2, 2)` does not: the filled triangle lies in the half-plane `x + y ≤ 2`.
example : ((2, 2) : ℝ × ℝ) ∉ filledTriangle (0, 0) (2, 0) (0, 2) := by
  intro h
  have hsub : filledTriangle (0, 0) (2, 0) (0, 2) ⊆ {p : ℝ × ℝ | p.1 + p.2 ≤ 2} := by
    refine convexHull_min ?_
      (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).isLinear 2)
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have h' := hsub h
  norm_num at h'

-- Edges are unordered: `((0, 2), (2, 0))` is the edge between `(2, 0)` and `(0, 2)`.
example : isTriangleEdge (0, 0) (2, 0) (0, 2) (0, 2) (2, 0) := by
  norm_num [isTriangleEdge]

-- A vertex paired with itself is not an edge.
example : ¬ isTriangleEdge (0, 0) (2, 0) (0, 2) (0, 0) (0, 0) := by
  norm_num [isTriangleEdge]

-- The circle through `(0, 0)`, `(2, 0)` and `(3, 3)` has center `(1, 2)` and squared radius `5`,
-- so `(0, 2)` lies strictly inside it, and that triangle is not Delaunay.
example : ¬ isDelaunay {(0, 0), (2, 0), (0, 2), (3, 3)} {((0, 0), (2, 0), (3, 3))} := by
  intro h
  refine h _ (Finset.mem_singleton_self _) (0, 2)
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) ?_
  refine ⟨(1, 2), √5, by positivity, ?_, ?_, ?_, ?_⟩ <;> norm_num [Real.sq_sqrt]

-- The theorem applies to the unit right triangle, three points in general position. The
-- triangles it gives cover `(1 / 4, 1 / 4)`, a point of the triangle, and miss `(1, 1)`.
example : ∃ tris : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
    isTriangulation ([(0, 0), (1, 0), (0, 1)] : List (ℝ × ℝ)).toFinset tris ∧
    isDelaunay ([(0, 0), (1, 0), (0, 1)] : List (ℝ × ℝ)).toFinset tris ∧
    (∃ t ∈ tris, ((1 / 4, 1 / 4) : ℝ × ℝ) ∈ filledTriangle t.1 t.2.1 t.2.2) ∧
    ∀ t ∈ tris, ((1, 1) : ℝ × ℝ) ∉ filledTriangle t.1 t.2.1 t.2.2 := by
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
  -- Three distinct points of the set are all of it, which is not collinear.
  have hgen3 : ∀ a ∈ ([(0, 0), (1, 0), (0, 1)] : List (ℝ × ℝ)).toFinset,
      ∀ b ∈ ([(0, 0), (1, 0), (0, 1)] : List (ℝ × ℝ)).toFinset,
      ∀ c ∈ ([(0, 0), (1, 0), (0, 1)] : List (ℝ × ℝ)).toFinset,
      a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
    intro a ha b hb c hc hab hac hbc hcol
    have hsub : ({a, b, c} : Finset (ℝ × ℝ)) ⊆
        ([(0, 0), (1, 0), (0, 1)] : List (ℝ × ℝ)).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h3 : ({a, b, c} : Finset (ℝ × ℝ)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, h3])
    apply hncol
    rw [← heq]
    simpa using hcol
  -- Four distinct points cannot be chosen from three.
  have hgen4 : ∀ a ∈ ([(0, 0), (1, 0), (0, 1)] : List (ℝ × ℝ)).toFinset,
      ∀ b ∈ ([(0, 0), (1, 0), (0, 1)] : List (ℝ × ℝ)).toFinset,
      ∀ c ∈ ([(0, 0), (1, 0), (0, 1)] : List (ℝ × ℝ)).toFinset,
      ∀ d ∈ ([(0, 0), (1, 0), (0, 1)] : List (ℝ × ℝ)).toFinset,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → ¬ cocircular a b c d := by
    intro a ha b hb c hc d hd hab hac had hbc hbd hcd
    have hsub : ({a, b, c, d} : Finset (ℝ × ℝ)) ⊆
        ([(0, 0), (1, 0), (0, 1)] : List (ℝ × ℝ)).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h4 : ({a, b, c, d} : Finset (ℝ × ℝ)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
    have := Finset.card_le_card hsub
    omega
  obtain ⟨tris, htri, hdel⟩ :=
    exists_delaunayTriangulation [(0, 0), (1, 0), (0, 1)] 3 hcard le_rfl hncol hgen3 hgen4
  have hcov := htri.2.2.2.1
  -- The convex hull of the three points lies in the half-plane `x + y ≤ 1`.
  have hhalf : convexHull ℝ (↑([(0, 0), (1, 0), (0, 1)] : List (ℝ × ℝ)).toFinset :
      Set (ℝ × ℝ)) ⊆ {p : ℝ × ℝ | p.1 + p.2 ≤ 1} := by
    refine convexHull_min ?_
      (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).isLinear 1)
    intro p hp
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  refine ⟨tris, htri, hdel, (hcov _).mp ?_, fun t ht h => ?_⟩
  · have hO : ((0, 0) : ℝ × ℝ) ∈ convexHull ℝ
        (↑([(0, 0), (1, 0), (0, 1)] : List (ℝ × ℝ)).toFinset : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have hA : ((1, 0) : ℝ × ℝ) ∈ convexHull ℝ
        (↑([(0, 0), (1, 0), (0, 1)] : List (ℝ × ℝ)).toFinset : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have hB : ((0, 1) : ℝ × ℝ) ∈ convexHull ℝ
        (↑([(0, 0), (1, 0), (0, 1)] : List (ℝ × ℝ)).toFinset : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have hM := (convex_convexHull ℝ _).segment_subset hA hB
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    refine (convex_convexHull ℝ _).segment_subset hO hM
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> norm_num
  · have h' := hhalf ((hcov _).mpr ⟨t, ht, h⟩)
    norm_num at h'

end Cslib.Algorithms.Lean.Geometry
