/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.RayQuotient

/-!
# Distance after attaching rays

Add the distance between the base points to the sum of the absolute differences of
all ray heights. The sum vanishes exactly when all heights agree.
-/

@[expose] public noncomputable section
open scoped NNReal
namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.RaySpace

variable {X : Type} [MetricSpace X] {n : ℕ} (a : Fin n → X)

/-- **Ray distance formula.** The metric is the sum of the base point distance and the
coordinate distances in the finitely many rays. -/
instance metric : MetricSpace (RaySpace a) where
  dist x y := dist (coord a x).1 (coord a y).1 + ∑ i, dist ((coord a x).2 i) ((coord a y).2 i)
  dist_self x := by simp
  dist_comm x y := by simp only [dist_comm]
  dist_triangle x y z := by
    calc
      _ ≤ (dist (coord a x).1 (coord a y).1 + dist (coord a y).1 (coord a z).1) +
          ∑ i, (dist ((coord a x).2 i) ((coord a y).2 i) +
                dist ((coord a y).2 i) ((coord a z).2 i)) :=
        add_le_add (dist_triangle ..) (Finset.sum_le_sum fun _ _ => dist_triangle ..)
      _ = _ := by rw [Finset.sum_add_distrib]; abel
  eq_of_dist_eq_zero {x y} h := by
    have hp := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
      dist_nonneg (x := (coord a x).2 i) (y := (coord a y).2 i))
    apply coord_injective a
    apply Prod.ext
    · apply dist_le_zero.mp
      linarith
    · funext i
      apply dist_le_zero.mp
      have hi := Finset.single_le_sum (f := fun j => dist ((coord a x).2 j) ((coord a y).2 j))
        (fun _ _ => dist_nonneg) (Finset.mem_univ i)
      linarith [dist_nonneg (x := (coord a x).1) (y := (coord a y).1)]

/-- **Core-to-core distance.** Attaching rays does not change distances on the core. -/
theorem dist_core (x y : X) : dist (mk a (.inl x)) (mk a (.inl y)) = dist x y := by
  change dist x y + ∑ _ : Fin n, dist (0 : ℝ) 0 = dist x y
  simp

/-- **Distance along a ray.** The ray coordinate is an isometry onto its image. -/
theorem dist_ray (i : Fin n) (s t : ℝ≥0) :
    dist (mk a (.inr (i, s))) (mk a (.inr (i, t))) = |(s : ℝ) - t| := by
  change dist (a i) (a i) + ∑ k, dist (if k = i then (s : ℝ) else 0)
    (if k = i then (t : ℝ) else 0) = _
  rw [dist_self, zero_add, Finset.sum_eq_single i]
  · simp [Real.dist_eq]
  · intro j _ hj
    simp [hj]
  · simp

/-- **Core-to-ray distance.** Travel to the attachment point, then move outward by the height. -/
theorem dist_core_ray (x : X) (i : Fin n) (t : ℝ≥0) :
    dist (mk a (.inl x)) (mk a (.inr (i, t))) = dist x (a i) + (t : ℝ) := by
  change dist x (a i) + ∑ k, dist (0 : ℝ) (if k = i then (t : ℝ) else 0) = _
  rw [Finset.sum_eq_single i]
  · simp [Real.dist_eq]
  · intro j _ hj
    simp [hj]
  · simp

/-- **Distance between different rays.** Add both heights to the distance between the two
attachment points, even when those points coincide. -/
theorem dist_distinct_rays {i j : Fin n} (hij : i ≠ j) (s t : ℝ≥0) :
    dist (mk a (.inr (i, s))) (mk a (.inr (j, t))) = (s : ℝ) + dist (a i) (a j) + t := by
  change dist (a i) (a j) + ∑ k, dist (if k = i then (s : ℝ) else 0)
    (if k = j then (t : ℝ) else 0) = _
  have H (k : Fin n) : dist (if k = i then (s : ℝ) else 0) (if k = j then (t : ℝ) else 0) =
      (if k = i then (s : ℝ) else 0) + (if k = j then (t : ℝ) else 0) := by
    by_cases hi : k = i
    · subst k
      simp [hij, Real.dist_eq]
    · split_ifs <;> simp_all [Real.dist_eq]
  simp_rw [H]
  simp [Finset.sum_add_distrib]
  abel

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.RaySpace
