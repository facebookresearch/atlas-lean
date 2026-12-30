/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.PartitionAssembly
public import MathlibExt.GraphTheory.PlanarQueueNumber.PlanarReduction
public import MathlibExt.GraphTheory.PlanarQueueNumber.RegionInterfaces

/-! # Passing from the outer cycle of the augmented drawing to the partition of the entire graph -/

namespace PlanarQueueNumber.Geometry.Faces

open Set SimpleGraph

/-- **All bounded faces.** All triangular cells and not the exterior node. -/
@[expose] public def allCells {V : Type*} [DecidableEq V] (G : SimpleGraph V) (f : V → ℝ × ℝ) :
    Set (Option (Cell G f)) := {x | x ≠ none}

private theorem outer_faces_info {V : Type*} [Finite V] [DecidableEq V] {f : V ⊕ Fin 3 → ℝ × ℝ}
    {G : SimpleGraph (V ⊕ Fin 3)} (gp : GeneralPosition f)
    (hm : Maximal (fun K => CrossingFree K f) G)
    (ho : 0 < orient (f (.inr 0)) (f (.inr 1)) (f (.inr 2)))
    (hin : ∀ v, Inside (f ∘ Sum.inr) (f (.inl v)))
    {x y : V ⊕ Fin 3} (he : G.Adj x y) :
    (leftOf G f x y ≠ none ∨ leftOf G f y x ≠ none) ∧
      ((leftOf G f x y = none ∨ leftOf G f y x = none) ↔ ∃ i j : Fin 3, x = .inr i ∧ y = .inr j) :=
        by
  let finiteV : Fintype V := Fintype.ofFinite V
  have hs := separated_of_free gp.1 hm.prop
  have on {a b : V ⊕ Fin 3} (h : ∃ c, LeftCandidate G f a b c) : leftOf G f a b ≠ none := by
    obtain ⟨c,hc⟩ := h
    rw [leftOf_eq_some hs gp (emptyTri_iff_leftCandidate.mpr hc)]; simp
  by_cases hinner : ∃ z, x = .inl z ∨ y = .inl z
  · obtain ⟨l,r⟩ := interior_edge_faces gp hm hin he hinner
    have hl := on l.exists; have hr := on r.exists
    refine ⟨Or.inl hl,⟨fun h => (h.elim hl hr).elim,?_⟩⟩
    rintro ⟨i,j,rfl,rfl⟩; simp at hinner
  · obtain ⟨i,rfl⟩ : ∃ i, x = .inr i := by cases x <;> simp_all
    obtain ⟨j,rfl⟩ : ∃ j, y = .inr j := by cases y <;> simp_all
    have hij : i ≠ j := fun eq => he.ne (congrArg Sum.inr eq)
    have next : ∀ i j : Fin 3, i ≠ j → i+1 = j ∨ j+1 = i := by decide
    rcases next i j hij with h | h
    · subst j
      have hl := on (outer_edge_faces gp hm ho hin i he).1.exists
      exact ⟨Or.inl hl,⟨fun _ => ⟨_,_,rfl,rfl⟩,fun _ => Or.inr (right_outer_none gp hm ho hin i
        he)⟩⟩
    · subst i
      have hr := on (outer_edge_faces gp hm ho hin j he.symm).1.exists
      exact ⟨Or.inr hr,⟨fun _ => ⟨_,_,rfl,rfl⟩,fun _ => Or.inl (right_outer_none gp hm ho hin j
        he.symm)⟩⟩

/-- **Cut of the full region.** With the outside node removed, the full set of cells contains
every edge of the augmented graph, and its cut consists precisely of the edges between the three
outer corners. -/
public theorem whole_region {V : Type*} [Finite V] [DecidableEq V] {f : V ⊕ Fin 3 → ℝ × ℝ}
    {G : SimpleGraph (V ⊕ Fin 3)} (gp : GeneralPosition f)
    (hm : Maximal (fun K => CrossingFree K f) G)
    (ho : 0 < orient (f (.inr 0)) (f (.inr 1)) (f (.inr 2)))
    (hin : ∀ v, Inside (f ∘ Sum.inr) (f (.inl v)))
    (outer : ∀ i j : Fin 3, i ≠ j → G.Adj (.inr i) (.inr j)) :
    regionGraph (allCells G f) = G ∧ edgeCut (allCells G f) = (⊥ : SimpleGraph V) ⊕g
      (⊤ : SimpleGraph (Fin 3)) := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  constructor
  · ext u v; exact ⟨And.left,fun h => ⟨h,(outer_faces_info gp hm ho hin h).1⟩⟩
  · ext u v
    constructor
    · rintro ⟨he,hn⟩
      change ¬ (_ ≠ none ↔ _ ≠ none) at hn
      obtain ⟨i, j, rfl, rfl⟩ := (outer_faces_info gp hm ho hin he).2.mp (by tauto)
      exact fun eq => he.ne (congrArg Sum.inr eq)
    · intro h
      rcases u with u | i <;> rcases v with v | j <;> simp_all only [sum_adj, bot_adj,top_adj]
      have hG := outer i j h
      have info := outer_faces_info gp hm ho hin hG
      have out := info.2.mpr ⟨i,j,rfl,rfl⟩
      refine ⟨hG,?_⟩; change ¬ (_ ≠ none ↔ _ ≠ none); have in' := info.1; tauto

/-- **Partition of the whole graph.** If $K$ is the whole graph with no isolated vertices, a
region partition certificate yields the required width-one partition and width-bounded quotient,
with only the used labels retained. -/
public noncomputable def partitionOfFullRegion {V : Type} [Fintype V] {G : SimpleGraph V} {r : V}
    {T : BFSParents G r} {D : Set V} {old : V → V} {k : ℕ} (C : RegionParts T G D old k)
    (support : ∀ v, v ∈ G.support) : PartitionBags G (fun v => G.dist v r) k := by
  classical
  let W := Set.range C.part
  let bag (t : C.bags.tree.Node) : Set W := Subtype.val ⁻¹' C.bags.bag t
  let tree : RootBags W k := {
    tree := C.bags.tree
    bag := bag
    size := fun t => by
      have e : (bag t).encard ≤ (C.bags.bag t).encard := Set.encard_le_encard_of_injOn
        (fun x h => h) Subtype.val_injective.injOn
      exact e.trans (C.bags.size t)
    ascend := fun v => C.bags.ascend v.val }
  refine ⟨W,inferInstance,fun v => ⟨C.part v,v,rfl⟩,fun {u v} hl hp =>
    C.thin _ (support u) _ (support v) hl (congrArg Subtype.val hp),tree,?_,?_⟩
  · rintro ⟨_,u,rfl⟩
    obtain ⟨v,hu⟩ := support u
    obtain ⟨t,ht,_⟩ := C.edge hu
    exact ⟨t,ht⟩
  · intro x y h _
    exact C.edge h

end PlanarQueueNumber.Geometry.Faces
