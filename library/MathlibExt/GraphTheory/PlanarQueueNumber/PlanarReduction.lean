/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.LayeredLayout
public import MathlibExt.GraphTheory.PlanarQueueNumber.BagAssembly
public import MathlibExt.GraphTheory.PlanarQueueNumber.FirstContact

/-! # Reduction of the finite planar queue bound to the rooted partition theorem -/

namespace PlanarQueueNumber

open SimpleGraph Geometry Geometry.Faces

/-- **Layered partition with quotient bags.** A width-one layered partition with a rooted bag
decomposition of its quotient. The labels are the parts, and an edge with distinct endpoint labels
must have both labels in a common bag. -/
public structure PartitionBags {V : Type} (G : SimpleGraph V) (layer : V → ℕ) (k : ℕ) where
  /-- **Part labels.** Type of part labels. -/
  Label : Type
  /-- **Finite label set.** The family of labels is finite. -/
  finite : Finite Label
  /-- **Label assignment.** The label of a vertex. -/
  part : V → Label
  /-- **Layer width.** Within a layer a label names at most one vertex. -/
  thin : ∀ {u v}, layer u = layer v → part u = part v → u = v
  /-- **Rooted bags.** Bounded rooted bags of labels. -/
  bags : RootBags Label k
  /-- **Vertex coverage.** Every label occurs in some bag. -/
  cover : ∀ x, ∃ t, x ∈ bags.bag t
  /-- **Edge coverage.** Every edge between distinct parts is covered. -/
  edge : ∀ {u v}, G.Adj u v → part u ≠ part v → ∃ t, part u ∈ bags.bag t ∧ part v ∈ bags.bag t

/-- **Treewidth of the quotient.** The quotient graph induced by a labeled vertex partition has
the width certified by the rooted bags, regardless of connectedness of the parts. -/
public theorem PartitionBags.quotient_width {V : Type} {G : SimpleGraph V} {layer : V → ℕ} {k : ℕ}
    (P : PartitionBags G layer k) : (G.map P.part).HasTreewidthAtMost k := by
  apply P.bags.realizes _ P.cover
  intro a b he
  obtain ⟨hne,u,v,h,rfl,rfl⟩ := he
  exact P.edge h hne

/-- **Restricting an augmented layout.** Restrict a breadth-first width-eight partition of an
augmentation to the original graph and obtain an order and 766 queue colors on its unordered
edges. -/
public theorem layout_of_augmentation {V X : Type} [Finite V] {G : SimpleGraph V}
    {H : SimpleGraph X}
    (embed : V → X) (hi : Function.Injective embed) (edges : ∀ {u v}, G.Adj u v → H.Adj (embed u)
      (embed v))
    (root : X) (P : PartitionBags H (fun v => H.dist v root) 8) :
    ∃ (ord : V → ℕ) (q : G.edgeSet → Fin 766), Function.Injective ord ∧
      ∀ v w x y (hvw : G.Adj v w) (hxy : G.Adj x y), ord v < ord x → ord x < ord y → ord y < ord w →
        q ⟨s(v,w),G.mem_edgeSet.mpr hvw⟩ ≠ q ⟨s(x,y),G.mem_edgeSet.mpr hxy⟩ := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  let fin : Finite P.Label := P.finite
  let labels : Fintype P.Label := Fintype.ofFinite _
  apply layout_766_of_partition (H := H.map P.part) (fun v => H.dist (embed v) root)
    (P.part ∘ embed)
  · exact fun h₁ h₂ => hi (P.thin h₁ h₂)
  · intro u v h
    have step := (edges h).diff_dist_adj (u := root)
    rw [dist_comm (u := embed u),dist_comm (u := embed v)]
    omega
  · exact fun h hn => map_adj_apply' (edges h) hn
  · exact P.quotient_width

/-- **Reduction to an enclosed partition.** If every enclosed maximal general-position drawing has
a width-eight, width-one partition in its outer-root BFS layers, every finite planar graph has a
766-queue layout. The hypothesis is only a partition theorem: it contains no queue layout or
queue-number assumption. -/
public theorem planar_layout_of_partition_theorem
    (partition : ∀ (V : Type) [Finite V] (H : SimpleGraph (V ⊕ Fin 3)) (f : V ⊕ Fin 3 → ℝ × ℝ),
      GeneralPosition f → Maximal (fun K => CrossingFree K f) H →
      0 < orient (f (.inr 0)) (f (.inr 1)) (f (.inr 2)) → (∀ v, Inside (f ∘ Sum.inr) (f (.inl v))) →
      (∀ i j : Fin 3, i ≠ j → H.Adj (.inr i) (.inr j)) → BFSParents H (.inr 0) →
      Nonempty (PartitionBags H (fun x => H.dist x (.inr 0)) 8))
    {V : Type} [Finite V] {G : SimpleGraph V} (hG : G.IsPlanar) :
    ∃ (ord : V → ℕ) (q : G.edgeSet → Fin 766), Function.Injective ord ∧
      ∀ v w x y (hvw : G.Adj v w) (hxy : G.Adj x y), ord v < ord x → ord x < ord y → ord y < ord w →
        q ⟨s(v,w),G.mem_edgeSet.mpr hvw⟩ ≠ q ⟨s(x,y),G.mem_edgeSet.mpr hxy⟩ := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  obtain ⟨f,H,inc,hm,hi,hpos,ho,hin⟩ := exists_enclosed_maximal hG
  have gp : GeneralPosition f := ⟨hi,hpos⟩
  have outer (i j : Fin 3) (hne : i ≠ j) : H.Adj (.inr i) (.inr j) := inc hne
  obtain ⟨T⟩ := exists_bfsParents (connected_enclosed gp hm ho hin outer) (.inr 0)
  obtain ⟨P⟩ := partition V H f gp hm ho hin outer T
  exact layout_of_augmentation Sum.inl Sum.inl_injective (fun h => inc h) (.inr 0) P

end PlanarQueueNumber
