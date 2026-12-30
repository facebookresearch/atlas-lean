/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Threading disjoint pairs through a complete cut

Treat internal matched pairs as two-vertex blocks and the remaining vertices of the larger
side as singleton blocks. Alternating these blocks with the smaller side visits each vertex once.
-/

namespace SimpleGraph
open Finset
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

private theorem block_listing (A : Finset V) (F : Finset (Finset V))
    (hdis : (F : Set (Finset V)).PairwiseDisjoint id)
    (hpair : ∀ E ∈ F, E ⊆ A ∧ ∃ x y : V, G.Adj x y ∧ E = {x, y}) :
    ∃ ls : List (List V), ls.flatten.toFinset = A ∧ ls.flatten.Nodup ∧
      ls.length + F.card = A.card ∧ ∀ l ∈ ls, l ≠ [] ∧ l.IsChain G.Adj := by
  induction F using Finset.induction_on generalizing A with
  | empty =>
    have single (l : List V) : (l.map (fun v ↦ [v])).flatten = l := by
      induction l with
      | nil => rfl
      | cons a l ih => simp [ih]
    refine ⟨A.toList.map (fun v ↦ [v]), ?_, ?_, by simp, ?_⟩
    · simp [single]
    · rw [single]
      exact A.nodup_toList
    · intro l hl
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
      simp
  | @insert E F hE ih =>
    obtain ⟨hEA, x, y, hxy, he⟩ := hpair E (mem_insert_self ..)
    have small (D) (hd : D ∈ F) : D ⊆ A \ E := by
      intro v hv
      refine mem_sdiff.mpr ⟨(hpair D (mem_insert_of_mem hd)).1 hv, ?_⟩
      have hne : D ≠ E := fun h ↦ hE (h ▸ hd)
      exact Finset.disjoint_left.mp (hdis (mem_insert_of_mem hd) (mem_insert_self ..) hne) hv
    obtain ⟨ls, hs, hn, hl, hw⟩ := ih (A \ E)
      (fun _ hx _ hy hne ↦ hdis (mem_insert_of_mem hx) (mem_insert_of_mem hy) hne)
      (fun D hd ↦ ⟨small D hd, (hpair D (mem_insert_of_mem hd)).2⟩)
    have hnd : [x, y].Nodup := by simp [hxy.ne]
    have hset : [x, y].toFinset = E := by simp [he]
    have hsz := card_sdiff_add_card_eq_card hEA
    have hE2 : E.card = 2 := by simp [he, hxy.ne]
    refine ⟨[x, y] :: ls, ?_, ?_, ?_, ?_⟩
    · rw [List.flatten_cons, List.toFinset_append, hset, hs, union_sdiff_of_subset hEA]
    · rw [List.flatten_cons, List.nodup_append]
      refine ⟨hnd, hn, ?_⟩
      intro u hu v hv eq
      subst v
      have hx : u ∈ E := hset ▸ List.mem_toFinset.mpr hu
      have hy : u ∈ A \ E := hs ▸ List.mem_toFinset.mpr hv
      exact (mem_sdiff.mp hy).2 hx
    · rw [List.length_cons, card_insert_of_notMem hE]
      omega
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · simp [hxy]
      · exact hw t ht

omit [DecidableEq V] in
private theorem thread_blocks {A B : Finset V}
    (hcross : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y) (ls : List (List V)) (bs : List V)
    (hl : ls.length = bs.length) (hpart : ∀ t ∈ ls, t ≠ [] ∧ t.IsChain G.Adj)
    (hA : ∀ x ∈ ls.flatten, x ∈ A) (hB : ∀ y ∈ bs, y ∈ B) :
    ∃ p : List V, p.Perm (ls.flatten ++ bs) ∧ p.IsChain G.Adj ∧
      (∀ x ∈ p.head?, x ∈ A) ∧ (∀ y ∈ p.getLast?, y ∈ B) := by
  induction ls generalizing bs with
  | nil =>
    obtain rfl : bs = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
    exact ⟨[], by simp, by simp, by simp, by simp⟩
  | cons l ls ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      obtain ⟨hn, hch⟩ := hpart l (List.mem_cons_self ..)
      have hb := hB b (List.mem_cons_self ..)
      have hla (x) (hx : x ∈ l) : x ∈ A :=
        hA x (List.mem_flatten.mpr ⟨l, List.mem_cons_self .., hx⟩)
      obtain ⟨p, hperm, hp, hfirst, hlast⟩ := ih bs (by simpa using hl)
        (fun t ht ↦ hpart t (List.mem_cons_of_mem _ ht))
        (fun x hx ↦ hA x (by rw [List.flatten_cons]; exact List.mem_append_right _ hx))
        (fun y hy ↦ hB y (List.mem_cons_of_mem _ hy))
      have hbp : (b :: p).IsChain G.Adj := hp.cons fun x hx ↦ (hcross x (hfirst x hx) b hb).symm
      refine ⟨l ++ b :: p, ?_, hch.append hbp ?_, ?_, ?_⟩
      · simpa only [List.flatten_cons, List.append_assoc] using
          List.Perm.append_left l ((hperm.cons b).trans List.perm_middle.symm)
      · intro x hx y hy
        have hy' : b = y := by simpa using hy
        exact hy' ▸ hcross x (hla x (List.mem_of_mem_getLast? hx)) b hb
      · intro x hx
        rw [List.head?_append_of_ne_nil l hn] at hx
        exact hla x (List.mem_of_mem_head? hx)
      · intro y hy
        rw [List.getLast?_append_of_ne_nil l (by simp : b :: p ≠ [])] at hy
        by_cases hp' : p = []
        · subst p
          have eq : b = y := by simpa using hy
          exact eq ▸ hb
        · exact hlast y (by simpa [List.getLast?_cons_of_ne_nil hp'] using hy)

/-- All cross edges together with disjoint internal edges on the larger side yield a Hamilton
cycle if the number of these internal edges is exactly the part-size difference. -/
public theorem isHamiltonian_of_complete_cross_pairs [Fintype V] (A : Finset V)
    (F : Finset (Finset V))
    (hm : 3 ≤ Fintype.card V) (hsize : A.card = Aᶜ.card + F.card)
    (hcross : ∀ x ∈ A, ∀ y ∈ Aᶜ, G.Adj x y) (hd : (F : Set (Finset V)).PairwiseDisjoint id)
    (hf : ∀ E ∈ F, E ⊆ A ∧ ∃ x y, G.Adj x y ∧ E = {x, y}) : G.IsHamiltonian := by
  obtain ⟨ls, hset, hn, hl, hchains⟩ := G.block_listing A F hd hf
  obtain ⟨p, hperm, hp, hfirst, hlast⟩ :=
    G.thread_blocks hcross ls Aᶜ.toList (by simp; omega) hchains
    (fun x hx ↦ hset ▸ List.mem_toFinset.mpr hx) (fun _ h ↦ mem_toList.mp h)
  have hnd : p.Nodup := hperm.nodup_iff.mpr (List.nodup_append.mpr ⟨hn, nodup_toList _,
    fun x hx y hy he ↦ (mem_compl.mp (mem_toList.mp hy)) (he ▸ hset ▸ List.mem_toFinset.mpr hx)⟩)
  have hmem (v : V) : v ∈ p := by
    apply hperm.mem_iff.mpr
    by_cases hv : v ∈ A
    · exact List.mem_append_left _ (List.mem_toFinset.mp (hset.symm ▸ hv))
    · exact List.mem_append_right _ (mem_toList.mpr (mem_compl.mpr hv))
  have hlen : p.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnd,
      eq_univ_of_forall (fun v ↦ List.mem_toFinset.mpr (hmem v)), card_univ]
  have hne : p ≠ [] := by rintro rfl; simp at hlen; omega
  let q := Walk.ofSupport p hne hp
  have hh := hfirst (p.head hne) (by simp [List.head?_eq_some_head hne])
  have ht := hlast (p.getLast hne) (by simp [List.getLast?_eq_some_getLast hne])
  let c := q.concat (hcross _ hh _ ht).symm
  have hcl : c.length = Fintype.card V := by
    rw [show c.length = _ from Walk.length_concat .., Walk.length_ofSupport, hlen]
    omega
  apply Walk.IsHamiltonianCycle.isHamiltonian (p := c)
  apply Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
  refine ⟨Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨?_, by omega⟩, hcl⟩
  simpa [c, q, Walk.isPath_def] using hnd

end SimpleGraph
