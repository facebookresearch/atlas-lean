/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TreeVertexIntegrity.Forest

/-!
# Disjoint obstructions to small components

On a valid forest every active label is reachable inside the active set from an exposed
root. A newly banked set is therefore connected through its new vertex and is disjoint from
all prior obstructions. Its cardinality is strictly greater than the cap.
-/

public section

namespace Cslib.Algorithms.Lean.TreeVertexIntegrity

open Finset SimpleGraph SimpleGraph.VertexIntegrity

variable {α : Type*} [DecidableEq α]

private structure Inv (F : Forest α) (k : ℕ) (z : Result α) : Prop where
  cut_sub : z.cut ⊆ F.verts
  active_sub : z.active ⊆ F.verts
  reach : ∀ x ∈ z.active, ∃ r ∈ F.roots, Within F.graph z.active r x
  length_eq : z.pack.length = z.cut.card
  separate : z.pack.Pairwise Disjoint
  blocks : ∀ B ∈ z.pack, B ⊆ F.verts ∧ Disjoint B z.active ∧ k < B.card ∧
    ∃ r ∈ B, ∀ x ∈ B, Within F.graph B r x

private theorem inv (F : Forest α) (k : ℕ) (v : F.Valid) : Inv F k (sweep k F) := by
  induction F with
  | empty => constructor <;> simp [sweep,Forest.verts]
  | join A B ia ib =>
    obtain ⟨va,vb,dis⟩ := v; have a := ia va; have b := ib vb
    constructor
    · exact union_subset_union a.cut_sub b.cut_sub
    · exact union_subset_union a.active_sub b.active_sub
    · intro x hx; rcases mem_union.mp hx with m | m
      · obtain ⟨r,mr,h⟩ := a.reach x m
        exact ⟨r,mem_union_left _ mr,h.mono le_sup_left subset_union_left⟩
      · obtain ⟨r,mr,h⟩ := b.reach x m
        exact ⟨r,mem_union_right _ mr,h.mono le_sup_right subset_union_right⟩
    · simp [sweep,a.length_eq,b.length_eq,card_union_of_disjoint (dis.mono a.cut_sub b.cut_sub)]
    · exact List.pairwise_append.mpr ⟨a.separate,b.separate,fun U m V n =>
        dis.mono (a.blocks _ m).1 (b.blocks _ n).1⟩
    · intro U m; rcases List.mem_append.mp m with m | m
      · obtain ⟨sub,sep,big,r,root,conn⟩ := a.blocks U m
        exact ⟨sub.trans subset_union_left,disjoint_union_right.mpr ⟨sep,dis.mono sub b.active_sub⟩,
          big,r,root,fun x h => (conn x h).mono le_sup_left Subset.rfl⟩
      · obtain ⟨sub,sep,big,r,root,conn⟩ := b.blocks U m
        exact ⟨sub.trans subset_union_right,
          disjoint_union_right.mpr ⟨dis.symm.mono sub a.active_sub,sep⟩,
          big,r,root,fun x h => (conn x h).mono le_sup_right Subset.rfl⟩
  | plant q F ih =>
    obtain ⟨vf,fresh⟩ := v; have a := ih vf
    let z := sweep k F; let S := insert q z.active; let T := Forest.plant q F
    have sub : S ⊆ T.verts := insert_subset_insert _ a.active_sub
    have connected (x : α) (hx : x ∈ S) : Within T.graph S q x := by
      rcases mem_insert.mp hx with rfl | m
      · exact ⟨mem_insert_self ..,mem_insert_self ..,.rfl⟩
      · obtain ⟨r,mr,h⟩ := a.reach x m
        obtain ⟨hr,hx,rp⟩ := h.mono (show F.graph ≤ T.graph from le_sup_left)
          (show z.active ⊆ S from subset_insert ..)
        have edge : T.graph.Adj q r :=
          Or.inr ⟨fun eq => fresh (eq ▸ F.roots_sub mr),Or.inl ⟨rfl,mr⟩⟩
        exact ⟨mem_insert_self ..,hx,(show (T.graph.induce (S : Set α)).Adj ⟨q,mem_insert_self ..⟩
          ⟨r,hr⟩ from edge).reachable.trans rp⟩
    have old (U) (m : U ∈ z.pack) : U ⊆ T.verts ∧ Disjoint U S ∧ k < U.card ∧
        ∃ r ∈ U, ∀ x ∈ U, Within T.graph U r x := by
      obtain ⟨us,sep,big,r,rr,c⟩ := a.blocks U m
      exact ⟨us.trans (subset_insert ..),disjoint_insert_right.mpr ⟨fun h => fresh (us h),sep⟩,
        big,r,rr,fun x h => (c x h).mono le_sup_left Subset.rfl⟩
    by_cases over : k < S.card
    · rw [sweep,ite_eq_left over]; constructor
      · exact insert_subset_insert _ a.cut_sub
      · exact empty_subset _
      · simp
      · have notCut : q ∉ z.cut := fun h => fresh (a.cut_sub h)
        simp [z] at notCut; simp [card_insert_of_notMem notCut,a.length_eq]
      · exact List.pairwise_cons.mpr ⟨fun U m => (old U m).2.1.symm,a.separate⟩
      · intro U m; rcases List.mem_cons.mp m with rfl | m
        · exact ⟨sub,disjoint_empty_right _,over,q,mem_insert_self ..,connected⟩
        · obtain ⟨us,_,b,c⟩ := old U m; exact ⟨us,disjoint_empty_right _,b,c⟩
    · rw [sweep,ite_eq_right over]; constructor
      · exact a.cut_sub.trans (subset_insert ..)
      · exact sub
      · exact fun x m => ⟨q,mem_singleton_self _,connected x m⟩
      · exact a.length_eq
      · exact a.separate
      · exact old

/-- **Deletion and packing certificate.** On a valid forest the sweep deletes only original
vertices and returns exactly as many pairwise disjoint connected oversized subsets as deletions.
Reachability for each witness uses the original graph induced on the witness itself.

Source: certificate proved here for the component cap of Drange et al.,
[§1, p. 2](https://arxiv.org/pdf/1403.6331v2#page=2). -/
theorem sweep_packing (F : Forest α) (v : F.Valid) (k : ℕ) :
    let z := sweep k F
    z.cut ⊆ F.verts ∧ z.active ⊆ F.verts ∧ z.pack.length = z.cut.card ∧ z.pack.Pairwise Disjoint ∧
      ∀ B ∈ z.pack, B ⊆ F.verts ∧ k < B.card ∧ ∃ r ∈ B, ∀ x ∈ B, Within F.graph B r x := by
  have a := inv F k v
  exact ⟨a.cut_sub,a.active_sub,a.length_eq,a.separate,fun B m =>
    ⟨(a.blocks B m).1,(a.blocks B m).2.2⟩⟩

end Cslib.Algorithms.Lean.TreeVertexIntegrity
