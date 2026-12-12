/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.MinimumSharedParseDirectory
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! # Smallest reusable dictionaries for one finite labeled parse -/

@[expose] public section
namespace ParseDict
open Finset

open ParseDirectory (nodes)

/-- **A record emits a finite tree by following its prescribed leaf label or ordered pair.**
Unused records may be empty or cyclic; only finite successful unfoldings count.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary productions. This deterministic dictionary semantics is local. Defined here. -/
def Emits {A V} (rule : V → Option (A ⊕ (V × V))) : ParseDirectory.Tree A → V → Prop
  | .leaf a,i => rule i=some (.inl a)
  | .fork l r,i => ∃ j k,rule i=some (.inr (j,k)) ∧ Emits rule l j ∧ Emits rule r k

/-- **A finite parse fits a deterministic dictionary precisely at its distinct-subtree bound.**
Repeated occurrences need no new records. Conversely a single record cannot produce
two different finite trees, even if unrelated addresses contain cycles. An attaining
dictionary uses the subtrees themselves as names and can be embedded in any larger
finite address space.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse trees. The sharp dictionary size is local. Proved here. -/
theorem capacity {A : Type*} [DecidableEq A] (t : ParseDirectory.Tree A) (n : Nat) :
    (∃ rule : Fin n → Option (A ⊕ (Fin n × Fin n)),∃ root,Emits rule t root) ↔
      (nodes t).card ≤ n := by
  classical
  have self (u : ParseDirectory.Tree A) : u ∈ nodes u := by cases u <;> simp [nodes]
  have closed (s u : ParseDirectory.Tree A) (m : u ∈ nodes s) : nodes u ⊆ nodes s := by
    induction s with
    | leaf a => have e := mem_singleton.mp m; subst u; rfl
    | fork l r il ir => rcases mem_insert.mp m with e|e
                        · subst u; rfl
                        · rcases mem_union.mp e with h|h
                          · exact (il h).trans (subset_union_left.trans (subset_insert ..))
                          · exact (ir h).trans (subset_union_right.trans (subset_insert ..))
  constructor
  · rintro ⟨rule,o,ok⟩
    have unique (a : ParseDirectory.Tree A) i (ha : Emits rule a i) b
        (hb : Emits rule b i) : a=b := by
      induction a generalizing i b with
      | leaf x => cases b with
        | leaf y => dsimp [Emits] at ha hb; grind
        | fork u v => obtain ⟨_,_,e,_,_⟩ := hb; dsimp [Emits] at ha; grind
      | fork l r il ir =>
        obtain ⟨j,k,e,jl,kr⟩ := ha; cases b with
        | leaf y => dsimp [Emits] at hb; grind
        | fork u v => obtain ⟨j',k',e',ju,kv⟩ := hb
                      have eq : j=j' ∧ k=k' := by grind
                      obtain ⟨rfl,rfl⟩ := eq; rw [il _ jl _ ju,ir _ kr _ kv]
    have all' (s : ParseDirectory.Tree A) i (em : Emits rule s i) :
        ∀ u ∈ nodes s,∃ j,Emits rule u j := by
      induction s generalizing i with
      | leaf a => intro u m; rw [mem_singleton.mp m]; exact ⟨i,em⟩
      | fork l r il ir => intro u m; rcases mem_insert.mp m with eq|h
                          · exact ⟨i,eq ▸ em⟩
                          · obtain ⟨j,k,_,jl,kr⟩ := em
                            exact (mem_union.mp h).elim (il _ jl u) (ir _ kr u)
    let code (u : ↥(nodes t)) := (all' t o ok u u.property).choose
    have inject : Function.Injective code := by
      intro u v e; apply Subtype.ext
      have l := (all' t o ok u u.property).choose_spec; change Emits rule u (code u) at l
      rw [e] at l; exact unique _ _ l _ (all' t o ok v v.property).choose_spec
    simpa using Fintype.card_le_of_injective code inject
  · intro size; let name : ↥(nodes t) ↪ Fin n := (Fintype.equivFin _).toEmbedding.trans
      (Fin.castLEEmb (by simpa using size))
    let recd (u : ↥(nodes t)) : A ⊕ (Fin n × Fin n) := match h : u.val with
      | .leaf a => .inl a
      | .fork l r => .inr (name ⟨l,closed t u u.property (by rw [h]; simp [nodes,self])⟩,
          name ⟨r,closed t u u.property (by rw [h]; simp [nodes,self])⟩)
    let rule (i : Fin n) := if h : ∃ u,name u=i then some (recd h.choose) else none
    have get u : rule (name u)=some (recd u) := by
      have h : ∃ v,name v=name u := ⟨u,rfl⟩
      simp only [rule,dite_eq_left h,name.injective h.choose_spec]
    have emit (u : ParseDirectory.Tree A) (m : u ∈ nodes t) : Emits rule u (name ⟨u,m⟩) := by
      induction u with
      | leaf a => exact get ⟨_,m⟩
      | fork l r il ir => exact ⟨_,_,get ⟨_,m⟩,il _,ir _⟩
    exact ⟨rule,_,emit t (self t)⟩

end ParseDict
