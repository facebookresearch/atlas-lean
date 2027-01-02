/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Numbering

/-!
# Parent lists for trees with numbered vertices
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads

open SimpleGraph Finset

variable {I : Instance} {u v : Fin I.1} {e : Job}

/-- An edge list that gives each vertex except the root `0` one parent with a smaller number. -/
structure Parents (I : Instance) : Prop where
  /-- Each edge goes from a smaller to a larger vertex and has positive length. -/
  ordered : ∀ e ∈ I.2.1, e.1 < e.2.1 ∧ 0 < e.2.2
  /-- The upper ends of the edges are `1, 2, 3, …`, in this order. -/
  targets : I.2.1.map (fun e => e.2.1) = List.range' 1 I.2.1.length
  /-- There is one more vertex than there are edges. -/
  length : I.1 = I.2.1.length + 1
  /-- The root is the vertex `0`. -/
  root : I.2.2.1 = 0

variable (H : Parents I)

include H in
private theorem target_lt (h : e ∈ I.2.1) : e.2.1 < I.1 := by
  have ht := List.mem_map_of_mem (f := fun e : Job => e.2.1) h
  rw [H.targets] at ht
  have hl := H.length
  simp at ht
  omega

include H in
private theorem target_inj {e' : Job} (h : e ∈ I.2.1) (h' : e' ∈ I.2.1)
    (he : e.2.1 = e'.2.1) : e = e' := by
  have hnd : (I.2.1.map (fun e => e.2.1)).Nodup := by rw [H.targets]; exact List.nodup_range'
  exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hnd)).mp hnd _ h _ h' he

/-- Adjacent vertices are the two ends of an edge in the list. -/
theorem edge_witness (h : (Graph I).Adj u v) :
    ∃ e ∈ I.2.1, (u.val = e.1 ∧ v.val = e.2.1) ∨ (v.val = e.1 ∧ u.val = e.2.1) := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, List.mem_map, Prod.mk.injEq] at h
  grind

include H in
/-- The ends of a listed edge are adjacent, and their edge has the listed length. -/
theorem edge_spec (h : e ∈ I.2.1) (ha : u.val = e.1) (hb : v.val = e.2.1) :
    (Graph I).Adj u v ∧ edgeLength I s(u, v) = e.2.2 := by
  have hlt := (H.ordered _ h).1
  constructor
  · have hne : u ≠ v := fun he => by have := congrArg Fin.val he; omega
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, List.mem_map]
    grind
  · let F := fun d : Job => decide (s(u.val, v.val) = s(d.1,d.2.1))
    have hex : (I.2.1.find? F).isSome := List.find?_isSome.mpr ⟨e,h,by simp [F,ha,hb]⟩
    obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp hex
    have hm := List.mem_of_find?_eq_some hd
    have hp := (H.ordered _ hm).1
    have hs : s(u.val, v.val) = s(d.1,d.2.1) := of_decide_eq_true (List.find?_some (p := F) hd)
    have hde : d = e := target_inj H hm h (by rcases Sym2.eq_iff.mp hs with h' | h' <;> omega)
    change ((I.2.1.find? F).map _).getD 0 = _
    rw [hd, hde]
    rfl

include H in
/-- An instance given by such a parent list is well formed. -/
theorem graph_valid : WellFormed I := by
  classical
  have hl := H.length
  let r : Fin I.1 := ⟨0, by omega⟩
  have hconn : (Graph I).Connected := by
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨r, fun v => ?_⟩
    induction v using WellFounded.induction (measure Fin.val).wf with
    | h v ih =>
      by_cases hz : v.val = 0
      · obtain rfl : v = r := Fin.ext hz
        exact ⟨.nil⟩
      have hv : v.val ∈ I.2.1.map (fun e => e.2.1) := by
        rw [H.targets]; simp; omega
      obtain ⟨e,he,hv⟩ := List.mem_map.mp hv
      have he' := (H.ordered e he).1
      let u : Fin I.1 := ⟨e.1, by omega⟩
      have hadj := (edge_spec H he (u := u) rfl hv.symm).1
      exact (ih u (show e.1 < v.val by omega)).trans hadj.reachable
  have hub : Nat.card (Graph I).edgeSet ≤ I.2.1.length := by
    let F := fun e : Job => s(e.1,e.2.1)
    have hs : (Graph I).edgeFinset.image (Sym2.map Fin.val) ⊆ (I.2.1.map F).toFinset := by
      intro t ht
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      induction z using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨e,he,h⟩ := edge_witness ((Graph I).mem_edgeSet.mp (mem_edgeFinset.mp hz))
        apply List.mem_toFinset.mpr
        refine List.mem_map.mpr ⟨e,he,?_⟩
        rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [F, ← ha, ← hb, Sym2.eq_swap]
    have hh := (card_le_card hs).trans (List.toFinset_card_le _)
    rw [card_image_of_injective _ (Sym2.map.injective Fin.val_injective), List.length_map,
      edgeFinset_card] at hh
    rwa [Nat.card_eq_fintype_card]
  have htree : (Graph I).IsTree := by
    have hlo := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_fin] at hlo
    rw [isTree_iff_connected_and_card, Nat.card_fin]
    exact ⟨hconn, by omega⟩
  refine ⟨⟨?_, ?_⟩, fun e he => (H.ordered e he).2, htree, by rw [H.root]; omega⟩
  · apply List.Nodup.of_map Prod.snd
    rw [List.map_map]
    change (I.2.1.map fun e => e.2.1).Nodup
    rw [H.targets]
    exact List.nodup_range'
  · intro e he
    have hh := (H.ordered _ he).1
    have hlt := target_lt H he
    refine ⟨hh.trans hlt, hlt, hh.ne, fun hm => ?_⟩
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp hm
    have := (H.ordered d hd).1
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
    omega

end MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads
