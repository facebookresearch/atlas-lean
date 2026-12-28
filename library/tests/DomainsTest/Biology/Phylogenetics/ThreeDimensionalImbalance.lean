/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.ThreeDimensionalImbalance

/-! # Tests for centroid-based 3D imbalance indices of rooted trees

* For every position and weight, the rooted 3D tree with a single vertex has all eight indices
  equal to $0$.
* The rooted 3D tree with one edge, of weight $1$, from the origin to the first unit vector has
  all eight indices equal to $0$.
* Each of the four statistics is $0$ when the centroid is the point itself, for every reference
  edge.
* For the reference edge from the origin to the third unit vector $e_3$, the point $e_3$ and the
  centroid $e_3 + e_1$ beside it, the centroid angle and the minimal centroid angle are $\pi/2$.
* For the same reference edge and point and the centroid $0$, on the edge's line on the side of the
  origin (directly in front of the point, in the source's words), the centroid angle is $\pi$, the
  minimal centroid angle and the relative centroid distance are $0$, and the expanded relative
  centroid distance is $2$.
* For a reference edge from a point to itself and a centroid other than the point, the centroid
  angle is $\pi/2$.
-/

public section

namespace DomainsTest.Biology.Phylogenetics.ThreeDimensionalImbalance

open Domains.Biology.Phylogenetics.ThreeDimensionalImbalance InnerProductGeometry

/-- The rooted 3D tree with a single vertex, at the position `q`, carrying the number `w`. -/
noncomputable def onePoint (q : EuclideanSpace ℝ (Fin 3)) (w : ℝ) : RootedTree3D Unit where
  root := ()
  parent := id
  parent_root := rfl
  exists_iterate_parent_eq_root _ := ⟨0, rfl⟩
  pos _ := q
  weight _ := w

/-- For every position and weight, all eight indices of the rooted 3D tree with a single vertex
are $0$. -/
theorem onePoint_imbalanceIndex (q : EuclideanSpace ℝ (Fin 3)) (w : ℝ) (ϖ : Weighting)
    (i : NodeStatistic) : (onePoint q w).imbalanceIndex ϖ i = 0 := by
  rw [RootedTree3D.imbalanceIndex_def]
  simp

/-- The rooted 3D tree on `Bool` with root `false` at the origin and one edge, of weight $1$, to
`true` at the first unit vector. -/
noncomputable def oneEdge : RootedTree3D Bool where
  root := false
  parent _ := false
  parent_root := rfl
  exists_iterate_parent_eq_root _ := ⟨1, rfl⟩
  pos b := if b then EuclideanSpace.single 0 1 else 0
  weight _ := 1

/-- The rooted 3D tree with one edge, of weight $1$, from the origin to the first unit vector has
all eight indices equal to $0$. -/
theorem oneEdge_imbalanceIndex (ϖ : Weighting) (i : NodeStatistic) :
    oneEdge.imbalanceIndex ϖ i = 0 := by
  have hT : oneEdge.HasPositiveEdges := by
    rw [RootedTree3D.hasPositiveEdges_iff]
    intro v hv
    have hv' : v = true := by simpa [oneEdge] using hv
    subst hv'
    have he : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ≠ 0 := by
      intro h
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
      simp at this
    refine ⟨by simp [oneEdge], ?_⟩
    simpa [oneEdge] using he.symm
  refine oneEdge.imbalanceIndex_eq_zero_of_forall_not_exists_child hT ?_ ϖ i
  rintro v hv ⟨c, -, hc⟩
  exact hv (by simpa [oneEdge] using hc.symm)

/-- Each of the four statistics is $0$ when the centroid is the point itself, for every reference
edge. -/
theorem eval_self (i : NodeStatistic) (p v s : EuclideanSpace ℝ (Fin 3)) : i.eval p v s s = 0 := by
  cases i <;> simp [NodeStatistic.eval_centroidAngle, NodeStatistic.eval_minimalCentroidAngle,
    NodeStatistic.eval_relativeCentroidDistance,
    NodeStatistic.eval_expandedRelativeCentroidDistance]

private lemma angle_single_one_single_three :
    angle (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (EuclideanSpace.single 2 1) =
      Real.pi / 2 := by
  rw [← inner_eq_zero_iff_angle_eq_pi_div_two, EuclideanSpace.inner_single_left]
  simp

/-- For the reference edge from the origin to $e_3$, the point $e_3$ and the centroid $e_3 + e_1$,
the centroid angle and the minimal centroid angle are $\pi/2$. -/
theorem eval_beside :
    NodeStatistic.centroidAngle.eval 0 (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1)
        (EuclideanSpace.single 2 1 + EuclideanSpace.single 0 1) = Real.pi / 2 ∧
      NodeStatistic.minimalCentroidAngle.eval 0 (EuclideanSpace.single 2 1)
        (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1 + EuclideanSpace.single 0 1) =
        Real.pi / 2 := by
  have hne : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + EuclideanSpace.single 0 1 ≠
      EuclideanSpace.single 2 1 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    simp at this
  rw [NodeStatistic.eval_centroidAngle, NodeStatistic.eval_minimalCentroidAngle,
    ite_eq_right hne, ite_eq_right hne, add_sub_cancel_left, sub_zero,
    angle_single_one_single_three]
  refine ⟨rfl, ?_⟩
  rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, min_self]

/-- For the reference edge from the origin to $e_3$, the point $e_3$ and the centroid $0$, on the
edge's line on the side of the origin (directly in front of the point, in the source's words), the
centroid angle is $\pi$, the minimal centroid angle and the relative centroid distance are $0$, and
the expanded relative centroid distance is $2$. -/
theorem eval_directly_in_front :
    NodeStatistic.centroidAngle.eval 0 (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) 0 =
        Real.pi ∧
      NodeStatistic.minimalCentroidAngle.eval 0 (EuclideanSpace.single 2 1)
        (EuclideanSpace.single 2 1) 0 = 0 ∧
      NodeStatistic.relativeCentroidDistance.eval 0 (EuclideanSpace.single 2 1)
        (EuclideanSpace.single 2 1) 0 = 0 ∧
      NodeStatistic.expandedRelativeCentroidDistance.eval 0 (EuclideanSpace.single 2 1)
        (EuclideanSpace.single 2 1) 0 = 2 := by
  have he : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ≠ 0 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
    simp at this
  have hne : (0 : EuclideanSpace ℝ (Fin 3)) ≠ EuclideanSpace.single 2 1 := he.symm
  have hA : angle ((0 : EuclideanSpace ℝ (Fin 3)) - EuclideanSpace.single 2 1)
      (EuclideanSpace.single 2 1 - 0) = Real.pi := by
    rw [zero_sub, sub_zero, angle_neg_self_of_ne_zero he]
  have hμ : Metric.infDist (0 : EuclideanSpace ℝ (Fin 3))
      (line[ℝ, (0 : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 2 1] :
        Set (EuclideanSpace ℝ (Fin 3))) = 0 :=
    Metric.infDist_zero_of_mem (left_mem_affineSpan_pair ℝ _ _)
  rw [NodeStatistic.eval_centroidAngle, NodeStatistic.eval_minimalCentroidAngle,
    NodeStatistic.eval_relativeCentroidDistance,
    NodeStatistic.eval_expandedRelativeCentroidDistance,
    ite_eq_right hne, ite_eq_right hne, ite_eq_right hne, ite_eq_right hne, hA, hμ, zero_div,
    ite_eq_right (by linarith [Real.pi_pos])]
  refine ⟨rfl, by rw [sub_self, min_eq_right Real.pi_pos.le], rfl, by ring⟩

/-- For a reference edge from a point $p$ to itself, a point $s$ and a centroid $c \ne s$, the
centroid angle is $\pi/2$. -/
theorem eval_degenerate_edge (p s c : EuclideanSpace ℝ (Fin 3)) (hc : c ≠ s) :
    NodeStatistic.centroidAngle.eval p p s c = Real.pi / 2 := by
  rw [NodeStatistic.eval_centroidAngle, ite_eq_right hc, sub_self, angle_zero_right]

end DomainsTest.Biology.Phylogenetics.ThreeDimensionalImbalance
