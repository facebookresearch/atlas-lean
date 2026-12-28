/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.ContactFrame
public import MathlibExt.GraphTheory.PlanarQueueNumber.RegionInterfaces
public import MathlibExt.GraphTheory.PlanarQueueNumber.TripodJunction

/-! # Interfaces and label separation for the three child regions -/

namespace PlanarQueueNumber.Geometry.Faces

open Set SimpleGraph

-- Cut edges are edges of the region they bound.
public theorem cut_le_region {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (A : Set (Option (Cell G f))) : edgeCut A ≤ regionGraph A := by
  classical
  intro u v h; refine ⟨h.1,?_⟩; have hh := h.2; tauto

/-- **Vanishing region with empty cut.** A child with zero boundary and no exterior node has empty
interior and empty edge graph. -/
public theorem empty_cut_region {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ}
    (gp : GeneralPosition f) (hs : Separated G f) {B : Set (Option (Cell G f))} (hn : none ∉ B)
    (h : edgeCut B = ⊥) : B = ∅ ∧ regionGraph B = ⊥ := by
  have emp : edgeCut (∅ : Set (Option (Cell G f))) = ⊥ := eq_bot_iff_forall_not_adj.mpr (by simp
    [edgeCut])
  have e := edgeCut_injective hs gp hn (Set.notMem_empty _) (h.trans emp.symm)
  exact ⟨e,e ▸ eq_bot_iff_forall_not_adj.mpr (by simp [regionGraph])⟩

/-- **Junction interfaces.** Interface conditions for joining face-region partitions at a
junction. -/
public structure Interfaces {V : Type} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (A : Set (Option (Cell G f))) (B : Fin 3 → Set (Option (Cell G f))) (J : Set V) where
  /-- **Junction boundary.** Every child boundary is in the junction; no interior child vertex is
  in it. -/
  border : ∀ i {x}, x ∈ (regionGraph (B i)).support → (x ∈ (edgeCut (B i)).support ↔ x ∈ J)
  /-- **Disjoint interiors.** Child interiors share no vertex. -/
  separate : ∀ i j x, x ∈ (regionGraph (B i)).support → x ∈ (regionGraph (B j)).support → x ∉ J →
    i = j
  /-- **Edge coverage.** Parent edges lie in a child or have both endpoints in the junction. -/
  edges : ∀ x y, (regionGraph A).Adj x y → (x ∈ J ∧ y ∈ J) ∨ ∃ i, (regionGraph (B i)).Adj x y

/-- **Interfaces from a face split.** The graph interfaces follow from the disjoint face
splitting, provided each junction vertex outside the old boundary lies on a child boundary, each
child boundary lies in the junction, and the central corners belong to the junction. -/
public theorem interfaces_of_split {V : Type} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ}
    (gp : GeneralPosition f) (hm : Maximal (fun H => CrossingFree H f) G) {A : Set (Option
      (Cell G f))}
    {B : Fin 3 → Set (Option (Cell G f))} {t : Cell G f} {J : Set V}
    (split : A = {some t} ∪ (B 0 ∪ (B 1 ∪ B 2))) (sub : ∀ i, B i ⊆ A)
    (pair : Pairwise (fun i j => Disjoint (B i) (B j))) (corners : (t.val : Set V) ⊆ J)
    (left : ∀ i, (edgeCut (B i)).support ⊆ J) (right : ∀ x ∈ J, x ∈ (edgeCut A).support ∨ ∃ i, x ∈
      (edgeCut (B i)).support) :
    Interfaces A B J := by
  let finiteV : Fintype V := Fintype.ofFinite V
  have border (i : Fin 3) (x : V) (hx : x ∈ (regionGraph (B i)).support) : x ∈ (edgeCut
    (B i)).support ↔ x ∈ J := by
    refine ⟨fun h => left i h,fun h => ?_⟩
    rcases right x h with h | ⟨j,hj⟩
    · exact parent_boundary_in_child gp hm (sub i) h hx
    · by_cases he : i = j
      · exact he ▸ hj
      · exact shared_vertex_boundary gp hm (pair he) hx (support_mono (cut_le_region _) hj)
  refine ⟨fun i {x} h => border i x h,fun i j x hi hj hn => by
    by_contra he; exact hn (left i (shared_vertex_boundary gp hm (pair he) hi hj)),?_⟩
  intro x y hxy
  rw [split,regionGraph_union,regionGraph_union,regionGraph_union] at hxy
  rcases hxy with h | h | h | h
  · have hs := separated_of_free gp.1 hm.prop
    rw [regionGraph_singleton hs gp,edgeCut_singleton_adj hs gp] at h
    exact Or.inl ⟨corners h.2.1,corners h.2.2⟩
  · exact Or.inr ⟨0,h⟩
  · exact Or.inr ⟨1,h⟩
  · exact Or.inr ⟨2,h⟩

/-- **Reservation of junction labels.** Each label of a junction made from first-contact legs
avoids the open interiors of the children. Old identifiers may lie outside the parent; new
identifiers belong to the junction. -/
public theorem junction_reserved {V : Type} {G : SimpleGraph V} {r : V} {T : BFSParents G r}
    {K : SimpleGraph V} {D : Set V} {old : V → V} {k : ℕ} (J : Junction T K D old k)
    (reserve : ∀ x ∈ D, old x ∉ K.support \ D) (head : ∀ x ∈ J.J \ D, J.label x ∈ J.J)
    {H : SimpleGraph V} {D' : Set V} (sub : H ≤ K) (border : ∀ x ∈ H.support, x ∈ D' ↔ x ∈ J.J) :
    ∀ x ∈ H.support \ D', x ∉ J.label '' J.J := by
  rintro x ⟨hx,hn⟩ ⟨y,hy,rfl⟩
  have no : J.label y ∉ J.J := fun h => hn ((border _ hx).mpr h)
  by_cases hd : y ∈ D
  · apply reserve y hd
    rw [← J.oldLabels y hd]; exact ⟨support_mono sub hx,fun h => no (J.oldSubset h)⟩
  · exact no (head _ ⟨hy,hd⟩)

end PlanarQueueNumber.Geometry.Faces
