/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.FirstContact

/-! # Tripod splits using the breadth-first paths to first boundary contact -/

namespace PlanarQueueNumber.Geometry.Faces

open SimpleGraph Set

-- All three vertices of a selected empty triangle belong to the region.
public theorem selected_corner {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (hgp : GeneralPosition f) (hs : Separated G f) {A : Set (Option (Cell G f))} {t : Fin 3 → V}
    (ht : EmptyTri f G (t 0) (t 1) (t 2)) (sel : some (cellOf ht) ∈ A) (i : Fin 3) :
    t i ∈ (regionGraph A).support := by
  have hside : leftOf G f (t i) (t (i+1)) = some (cellOf ht) := by
    fin_cases i
    · exact leftOf_eq_some hs hgp ht
    · exact (leftOf_eq_some hs hgp ht.cyclic).trans (congrArg some (cellOf_cyclic ht))
    · exact (leftOf_eq_some hs hgp ht.cyclic.cyclic).trans
        (congrArg some ((cellOf_cyclic ht.cyclic).trans (cellOf_cyclic ht)))
  exact (show (regionGraph A).Adj (t i) (t (i+1)) from ⟨tripodSideAdj ht i,Or.inl
    (hside ▸ sel)⟩).mem_support_left

private theorem matching_arc {V : Type*} {G : SimpleGraph V} {s t : Fin 3 → V}
    (P : ∀ i : Fin 3, G.Walk (s i) (s (i+1))) (label : V → Fin 3) (rainbow : ∀ i, label (t i) = i)
    (arcs : ∀ i v, v ∈ (P i).support → label v = i ∨ label v = i+1) (i : Fin 3) {u v : V}
    (he : (walkChain (parentWalk P)).Adj u v) (hside : (edge (t i) (t (i+1))).Adj u v) :
    (walkChain (P i)).Adj u v := by
  classical
  have inArc : ∃ j, (walkChain (P j)).Adj u v := by
    simp only [parentWalk,walkChain_append,symmDiff_def,sup_adj,sdiff_adj] at he
    rcases he with ⟨h,_⟩ | ⟨(⟨h,_⟩ | ⟨h,_⟩),_⟩
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨j,hj⟩ := inArc
  have hmem : s(u,v) ∈ (P j).edges := by
    apply List.count_pos_iff.mp
    have ho := Nat.odd_iff.mp (walkChain_adj_iff.mp hj); omega
  have hu := arcs j u ((P j).fst_mem_support_of_mem_edges hmem)
  have hv := arcs j v ((P j).snd_mem_support_of_mem_edges hmem)
  have unique : ∀ i j : Fin 3, (i = j ∨ i = j+1) → (i+1 = j ∨ i+1 = j+1) → i = j := by decide
  have eij : i = j := by
    rcases (edge_adj .. |>.mp hside).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [rainbow] at hu hv
    · exact unique i j hu hv
    · exact unique i j hv hu
  exact eij ▸ hj

/-- **Splitting at first contacts.** A selected rainbow face and boundary arcs between its first
contacts determine a split. The arcs form a simple parent cycle and each arc uses just its two
successive contact colors. The legs are constructed by breadth-first parent steps, lie in the
parent region, and end at their first boundary vertex. Children bound disjoint proper subsets,
with the chosen face left over. -/
public theorem split_at_contacts {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (hgp : GeneralPosition f) (hm : Maximal (fun H => CrossingFree H f) G)
    {r : V} (T : BFSParents G r) (A : Set (Option (Cell G f))) (hA : none ∉ A)
    (hr : r ∈ (regionGraph A).support → r ∈ (edgeCut A).support) {t : Fin 3 → V}
    (center : EmptyTri f G (t 0) (t 1) (t 2)) (ht : some (cellOf center) ∈ A) (label : V → Fin 3)
    (rainbow : ∀ i, label (T.contact (edgeCut A).support (t i)) = i)
    (P : ∀ i : Fin 3, G.Walk (T.contact (edgeCut A).support (t i)) (T.contact (edgeCut A).support (t
      (i+1))))
    (hp : (parentWalk P).IsCycle) (hb : edgeCut A = (parentWalk P).toSubgraph.spanningCoe)
    (arcs : ∀ i v, v ∈ (P i).support → label (T.contact (edgeCut A).support v) = i ∨
      label (T.contact (edgeCut A).support v) = i+1) :
    ∃ (Q : ∀ i, G.Walk (t i) (T.contact (edgeCut A).support (t i))) (B : Fin 3 → Set (Option
      (Cell G f))),
      (∀ i, T.Up (Q i) ∧ Along (fun u v => u ∉ (edgeCut A).support ∧ (regionGraph A).Adj u v)
        (Q i) ∧
        ∀ v ∈ (Q i).support, T.contact (edgeCut A).support v = T.contact (edgeCut A).support
          (t i)) ∧
      (∀ i, none ∉ B i ∧ edgeCut (B i) = walkChain (childWalk P Q (tripodSideAdj center) i)) ∧
      A = {some (cellOf center)} ∪ (B 0 ∪ (B 1 ∪ B 2)) ∧ (∀ i, some (cellOf center) ∉ B i) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧ ∀ i, B i ⊂ A := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  have hs := separated_of_free hgp.1 hm.prop
  let paint v := label (T.contact (edgeCut A).support v)
  have leg (i : Fin 3) := (first_boundary_contact hgp hm T A hr (selected_corner hgp hs center ht
    i)).2
  choose Q hup hreg hhit using leg
  have chain (i : Fin 3) := contact_leg_edges T (hup i) (hreg i) paint
    (fun z hz => congrArg label (hhit i z hz))
  obtain ⟨B,hB⟩ := split_by_forest_tripod (M := T.monochrome paint) hgp hm P Q hp center hA hb ht
    paint rainbow
    (T.monochrome_acyclic paint) (fun _ _ h => h.2) (fun i => (chain i).1)
    (fun i u v h => ((sdiff_adj ..).mp ((chain i).2 h)).1.2)
    (fun i u v he h => ((sdiff_adj ..).mp ((chain i).2 h)).2 he)
    (fun i u v he hside => matching_arc P paint rainbow arcs i (by
      rwa [walkChain_of_trail hp.isTrail,← hb]) hside)
  exact ⟨Q,B,fun i => ⟨hup i,hreg i,hhit i⟩,hB⟩

end PlanarQueueNumber.Geometry.Faces
