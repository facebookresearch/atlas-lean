/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Defs
import Mathlib.Topology.Connected.Clopen

/-!
# Components of a punctured star

A finite disjoint partition into nonempty, connected, relatively closed sets is the
component partition. For the arms of a metric star, relative closedness follows by
including the endpoints and taking the compact image of a closed real interval.
-/

open Set
namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph

variable {X : Type} {ι : Type} [Finite ι]

private theorem count_partition [TopologicalSpace X] (S : Set X) (A : ι → Set X)
    (hA : ∀ i, IsConnected (A i)) (hcover : ∀ x, x ∈ S ↔ ∃ i, x ∈ A i)
    (hdis : ∀ {i j x}, x ∈ A i → x ∈ A j → i = j)
    (hclosed : ∀ i, IsClosed (Subtype.val ⁻¹' A i : Set S)) :
    let C : Set (Set X) := {c | ∃ x ∈ S, c = connectedComponentIn S x}
    C.Finite ∧ C.ncard = Nat.card ι := by
  have hc (i : ι) : IsClopen (Subtype.val ⁻¹' A i : Set S) := by
    refine ⟨hclosed i, ?_⟩
    rw [← isClosed_compl_iff]
    have he : (Subtype.val ⁻¹' A i : Set S)ᶜ = ⋃ j : {j // j ≠ i}, Subtype.val ⁻¹' A j.val := by
      ext x
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := (hcover x).mp x.property
        exact mem_iUnion.mpr ⟨⟨j, fun h => hx (h ▸ hj)⟩, hj⟩
      · intro hx hi
        obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact j.property (hdis hj hi)
    rw [he]
    exact isClosed_iUnion_of_finite (fun j => hclosed j.val)
  have hcomp {i x} (hx : x ∈ A i) : connectedComponentIn S x = A i := by
    have hsub : A i ⊆ S := fun y hy => (hcover y).mpr ⟨i, hy⟩
    refine Set.Subset.antisymm ?_ ((hA i).isPreconnected.subset_connectedComponentIn hx hsub)
    rw [connectedComponentIn_eq_image (hsub hx)]
    exact image_subset_iff.mpr ((hc i).connectedComponent_subset hx)
  have he : {c | ∃ x ∈ S, c = connectedComponentIn S x} = range A := by
    ext c
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := (hcover x).mp hx
      exact ⟨i, (hcomp hi).symm⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨x, hx⟩ := (hA i).nonempty
      exact ⟨x, (hcover x).mpr ⟨i, hx⟩, (hcomp hx).symm⟩
  refine ⟨he ▸ finite_range A, ?_⟩
  rw [he, ncard_range_of_injective]
  intro i j hij
  obtain ⟨x, hx⟩ := (hA i).nonempty
  exact hdis hx (hij ▸ hx)

/-- **Punctured-star component count.** Suppose finitely many continuous arms cover the
punctured ball of radius $r>0$, agree with their radial distance on $[0,r]$, and do not
meet at interior parameters. Its number of components equals the number of arms. -/
public theorem count_star [MetricSpace X] (x : X) {r : ℝ} (hr : 0 < r) (f : ι → ℝ → X)
    (hcont : ∀ i, Continuous (f i))
    (hrad : ∀ i t, t ∈ Icc 0 r → dist (f i t) x = t)
    (hd : ∀ {i j s t}, s ∈ Ioo 0 r → t ∈ Ioo 0 r → f i s = f j t → i = j)
    (hcov : ∀ y ∈ Metric.ball x r \ {x}, ∃ i, y ∈ f i '' Ioo 0 r) :
    let C : Set (Set X) := {c | ∃ y ∈ Metric.ball x r \ {x},
      c = connectedComponentIn (Metric.ball x r \ {x}) y}
    C.Finite ∧ C.ncard = Nat.card ι := by
  let S := Metric.ball x r \ {x}
  let A (i : ι) := f i '' Ioo 0 r
  have hmem (i : ι) {t : ℝ} (ht : t ∈ Ioo 0 r) : f i t ∈ S := by
    have h := hrad i t ⟨ht.1.le, ht.2.le⟩
    exact ⟨Metric.mem_ball.mpr (h.trans_lt ht.2), dist_pos.mp (h.symm ▸ ht.1)⟩
  apply count_partition S A
  · intro i
    exact (isConnected_Ioo hr).image _ (hcont i).continuousOn
  · exact fun y => ⟨hcov y, fun ⟨i, t, ht, h⟩ => h ▸ hmem i ht⟩
  · exact fun ⟨s, hs, he⟩ ⟨t, ht, h⟩ => hd hs ht (he.trans h.symm)
  · intro i
    have he : (Subtype.val ⁻¹' A i : Set S) = Subtype.val ⁻¹' (f i '' Icc 0 r) := by
      ext y
      constructor
      · exact fun ⟨t, ht, h⟩ => ⟨t, ⟨ht.1.le, ht.2.le⟩, h⟩
      · rintro ⟨t, ht, h⟩
        have ht' := hrad i t ht
        rw [h] at ht'
        exact ⟨t, ⟨ht' ▸ dist_pos.mpr y.property.2, ht' ▸ Metric.mem_ball.mp y.property.1⟩, h⟩
    rw [he]
    exact (isCompact_Icc.image (hcont i)).isClosed.preimage continuous_subtype_val

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph
