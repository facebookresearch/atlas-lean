/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Convex.Measure
import MathlibExt.Geometry.ConvexFairPartitionOpenGardenProblem720

/-!
# Fair partitions of a triangle

The right triangle with vertices `(0, 0)`, `(1, 0)` and `(0, 1)` is a convex polygon. It therefore
has convex fair partitions into three and into six pieces, a prime and a composite number of pieces.
In a fair partition of a convex polygon into `n` pieces, every piece has one `n`-th of the area.
-/

open MeasureTheory
open MathlibExt.Geometry.ConvexFairPartitionOpenGardenProblem720Wanted

namespace MathlibExtTest.Geometry.ConvexFairPartitionOpenGardenProblem720

/-- The vertices of the right triangle. -/
private noncomputable def vertex : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[0, 1]]

private lemma isConvexPolygon_triangle :
    IsConvexPolygon (convexHull ℝ (Set.range vertex)) := by
  classical
  refine ⟨Finset.univ.image vertex, by simp, ?_⟩
  refine ⟨!₂[1 / 4, 1 / 4], mem_interior.2
    ⟨{z | 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 < 1}, fun z hz => ?_, ?_, ?_⟩⟩
  · obtain ⟨h0, h1, h2⟩ := hz
    have hv : ∀ i, vertex i ∈ convexHull ℝ (Set.range vertex) := fun i =>
      subset_convexHull ℝ _ (Set.mem_range_self i)
    have h := (convex_convexHull ℝ (Set.range vertex)).sum_mem (t := Finset.univ)
      (w := ![1 - z 0 - z 1, z 0, z 1]) (z := vertex)
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring) fun i _ => hv i
    convert h using 1
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three, vertex]
  · have h0 : IsOpen {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    have h1 : IsOpen {z : EuclideanSpace ℝ (Fin 2) | 0 < z 1} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    have h2 : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z 0 + z 1 < 1} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    exact h0.inter (h1.inter h2)
  · norm_num

/-- A prime number of pieces. -/
example : ∃ Q : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)),
    IsConvexFairPartition (convexHull ℝ (Set.range vertex)) Q :=
  convexFairPartitionExists_holds 3 (by norm_num) _ isConvexPolygon_triangle

/-- A composite number of pieces, not a prime power: fair partition with equal areas/perimeters. -/
example : ∃ Q : Fin 6 → Set (EuclideanSpace ℝ (Fin 2)),
    IsConvexFairPartition (convexHull ℝ (Set.range vertex)) Q ∧
      (∀ i j, volume (Q i) = volume (Q j)) ∧
      (∀ i j, μH[1] (frontier (Q i)) = μH[1] (frontier (Q j))) := by
  obtain ⟨Q, hQ⟩ :=
    convexFairPartitionExists_holds 6 (by norm_num) _ isConvexPolygon_triangle
  exact ⟨Q, hQ, hQ.2.2.2.1, hQ.2.2.2.2⟩

/-- In a fair partition into `n` pieces, `n` times the area of a piece is the whole area. -/
example (n : ℕ) (hn : 0 < n) (P : Set (EuclideanSpace ℝ (Fin 2))) (hP : IsConvexPolygon P) :
    ∃ Q : Fin n → Set (EuclideanSpace ℝ (Fin 2)), IsConvexFairPartition P Q ∧
      ∀ i, n * volume (Q i) = volume P := by
  obtain ⟨Q, hQ⟩ := convexFairPartitionExists_holds n hn P hP
  refine ⟨Q, hQ, fun i => ?_⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := hQ
  have hd : Pairwise (Function.onFun (AEDisjoint volume) Q) := by
    intro j k hjk
    have hnull : ∀ l, volume (Q l \ interior (Q l)) = 0 := fun l =>
      measure_mono_null (Set.sdiff_subset_sdiff_left subset_closure)
        ((h1 l).1.addHaar_frontier volume)
    refine measure_mono_null (t := (Q j \ interior (Q j)) ∪ (Q k \ interior (Q k))) ?_
      (measure_union_null (hnull j) (hnull k))
    rintro z ⟨hj, hk⟩
    by_cases hz : z ∈ interior (Q j)
    · exact Or.inr ⟨hk, fun hz' => Set.disjoint_left.1 (h3 j k hjk) hz hz'⟩
    · exact Or.inl ⟨hj, hz⟩
  rw [← h2, measure_iUnion₀ hd fun j => (h1 j).2.1.measurableSet.nullMeasurableSet, tsum_fintype,
    Finset.sum_congr rfl fun j _ => h4 j i]
  simp

end MathlibExtTest.Geometry.ConvexFairPartitionOpenGardenProblem720
