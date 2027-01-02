/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Basic.Real.Basic

/-!
# Secant lines and comparability

For a pair of points whose segment misses a convex set, the line through the pair meets the set
exactly when one point lies in the convex hull of the other point with the set.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set
open scoped Affine

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem exists_collinear_of_mem_hull_insert {P : Set E} (hP : Convex ℝ P) {x y : E}
    (hne : x ≠ y) (hy : y ∈ convexHull ℝ (insert x P)) : ∃ p ∈ P, Collinear ℝ {p, x, y} := by
  rcases P.eq_empty_or_nonempty with rfl | hN
  · simp_all [eq_comm]
  rw [convexHull_insert hN, hP.convexHull_eq, convexJoin_singleton_left] at hy
  obtain ⟨p, hp, hseg⟩ := mem_iUnion₂.mp hy
  refine ⟨p, hp, ?_⟩
  have hcol := (mem_segment_iff_wbtw.mp hseg).symm.collinear
  rwa [pair_comm y x] at hcol

/-- **A secant detects comparability.** Let $P$ be a convex set in a real vector space and let
$x,y$ be distinct points with $[x,y]\cap P=\varnothing$. The line through $x,y$ meets $P$ if and
only if $x\in\operatorname{conv}(P\cup\{y\})$ or $y\in\operatorname{conv}(P\cup\{x\})$. -/
public theorem line_meets_iff_comparable {P : Set E} (hP : Convex ℝ P) {x y : E} (hne : x ≠ y)
    (hseg : Disjoint (segment ℝ x y) P) :
    (∃ p ∈ P, p ∈ line[ℝ, x, y]) ↔
      x ∈ convexHull ℝ (insert y P) ∨ y ∈ convexHull ℝ (insert x P) := by
  constructor
  · rintro ⟨p, hp, hline⟩
    rcases (collinear_insert_of_mem_affineSpan_pair hline).wbtw_or_wbtw_or_wbtw with ha | hb | hc
    · exact Or.inl (segment_subset_convexHull (mem_insert_of_mem _ hp) (mem_insert _ _)
        ha.mem_segment)
    · exact Or.inr (segment_subset_convexHull (mem_insert _ _) (mem_insert_of_mem _ hp)
        hb.mem_segment)
    · exact (Set.disjoint_left.mp hseg hc.symm.mem_segment hp).elim
  · intro h
    obtain ⟨p, hp, hcol⟩ : ∃ p ∈ P, Collinear ℝ {p, x, y} := by
      rcases h with h | h
      · obtain ⟨p, hp, hcol⟩ := exists_collinear_of_mem_hull_insert hP hne.symm h
        exact ⟨p, hp, by rwa [pair_comm] at hcol⟩
      · exact exists_collinear_of_mem_hull_insert hP hne h
    exact ⟨p, hp, hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne⟩

end MathlibExt.Combinatorics.ConvexPosition3D
