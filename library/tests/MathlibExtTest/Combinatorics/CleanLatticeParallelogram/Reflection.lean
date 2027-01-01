/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CleanLatticeParallelogram.Reflection

/-! # Point reflection on degenerate, standard and square parallelograms -/

open MetaMathlibExt

-- A zero side collapses the parallelogram to a segment, possibly a single point.
example (u : ℝ × ℝ) :
    (fun p => u - p) '' latticeParallelogram u 0 = latticeParallelogram u 0 ∧
      Isometry (fun p => u - p) := by
  simpa only [add_zero] using latticeParallelogram_symmetry u 0

-- For the smallest admissible pair, reflection takes the origin to the opposite vertex.
example : ((2, 2) : ℝ × ℝ) ∈ stdCleanParallelogram 1 2 := by
  rw [← (stdCleanParallelogram_symmetry (a := 1) (n := 2) le_rfl (by decide) (by decide)).1]
  refine ⟨(0, 0), ⟨0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, ?_⟩, ?_⟩
  · simp
  · norm_num

-- The metric assertion applies to arbitrary points of the plane, not just points in the set.
example (p q : ℝ × ℝ) :
    dist (2 - p.1, 2 - p.2) (2 - q.1, 2 - q.2) = max |p.1 - q.1| |p.2 - q.2| := by
  have h := stdCleanParallelogram_symmetry (a := 1) (n := 2) le_rfl (by decide) (by decide)
  simpa only [Nat.cast_one, Nat.cast_ofNat, one_add_one_eq_two, Prod.dist_eq, Real.dist_eq]
    using h.2.dist_eq p q

-- The shared edge belongs to both closed triangles away from the square's boundary.
example :
    ((3 / 4, 1 / 4) : ℝ × ℝ) ∈ convexHull ℝ {(1, 0), (0, 1), (1, 1)} ∩
      interior (latticeParallelogram (1, 0) (0, 1)) := by
  let u : ℝ × ℝ := (1, 0)
  let v : ℝ × ℝ := (0, 1)
  have htriangle : ((1 / 4, 3 / 4) : ℝ × ℝ) ∈ convexHull ℝ {0, u, v} := by
    have hu := subset_convexHull ℝ {0, u, v} (by simp : u ∈ _)
    have hv := subset_convexHull ℝ {0, u, v} (by simp : v ∈ _)
    convert convex_convexHull ℝ _ hu hv (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num) using 1
    norm_num [u, v]
  have hinterior : ((1 / 4, 3 / 4) : ℝ × ℝ) ∈ interior (latticeParallelogram u v) := by
    refine interior_maximal (t := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
      ?_ (isOpen_Ioo.prod isOpen_Ioo) ?_
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨x, y, hx.1.le, hx.2.le, hy.1.le, hy.2.le, by simp [u, v]⟩
    · norm_num [Set.mem_prod, Set.mem_Ioo]
  have h := (antidiagonal_triangle_bijOn (u := u) (v := v)).mapsTo ⟨htriangle, hinterior⟩
  convert h using 1 <;> norm_num [u, v]
