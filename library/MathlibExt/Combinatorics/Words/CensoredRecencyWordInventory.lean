/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Inverse census for censored recency ranks -/

@[expose] public section
namespace RecencyWord
open Finset

/-- **Touching a letter moves it to the front, evicting the tail beyond capacity.**
The initial buffer is a list of distinct letters, most recent first.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
finite words. This recency update is local. Defined here. -/
def touch {A : Type*} [DecidableEq A] (c : Nat) (x : A) (L : List A) :=
  (x::L.erase x).take c

/-- **A miss hides the letter; a hit discloses its index in the current buffer.**
The record and the word have equal length. The update is made on misses as well as hits.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word positions. This censored readout is local. Defined here. -/
def Fits {A : Type*} [DecidableEq A] (c : Nat) : List A → List (Option Nat) → List A → Prop
  | _,[],[] => True
  | L,t::ts,x::xs => (match t with | none => x ∉ L | some j => L[j]?=some x) ∧
      Fits c (touch c x L) ts xs
  | _,_,_ => False

/-- **The rank recurrence separates fresh misses from returns of evicted letters.**
Its state records alphabet size, capacity, distinct letters seen, buffer size and the
requested final distinct population. Both unseen and evicted alternatives retain their
full letter multiplicity.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
finite alphabets. The censored inverse recurrence is local. Defined here. -/
def ways (q c : Nat) : List (Option Nat) → Nat → Nat → Nat → Nat
  | [],s,_,d => if s=d then 1 else 0
  | some j::ts,s,l,d => if j < l then ways q c ts s l d else 0
  | none::ts,s,l,d => (s-l)*ways q c ts s (min c (l+1)) d+
      (q-s)*ways q c ts (s+1) (min c (l+1)) d

/-- **The recurrence counts distinct complete words at each possible final alphabet occupancy.**
Start from a duplicate-free buffer of length at most $c$ contained in a given set of
previously seen letters. Words that give the same observed ranks are counted once per distinct
letter string, including misses when the buffer is empty or its capacity is zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
finite words. The inverse census is local. Proved here. -/
theorem census {A : Type*} [Fintype A] [DecidableEq A] (c d : Nat) (ts : List (Option Nat))
    (S : Finset A) (L : List A) (nd : L.Nodup) (size : L.length ≤ c) (seen : L.toFinset ⊆ S) :
    ∃ W : Finset (List A),(∀ w,w ∈ W ↔ Fits c L ts w ∧ (S ∪ w.toFinset).card=d) ∧
      W.card=ways (Fintype.card A) c ts S.card L.length d := by
  classical
  induction ts generalizing S L with
  | nil =>
    refine ⟨if S.card=d then {[]} else ∅,?_,?_⟩
    · intro w; by_cases h : S.card=d <;> cases w <;> simp [h,Fits]
    · by_cases h : S.card=d <;> simp [h,ways]
  | cons t ts ih =>
    have inv (x : A) : (touch c x L).Nodup ∧ (touch c x L).length ≤ c ∧
        (touch c x L).toFinset ⊆ insert x S := by
      have h : (x::L.erase x).Nodup := List.nodup_cons.mpr ⟨nd.not_mem_erase,nd.erase _⟩
      refine ⟨h.sublist (List.take_sublist ..),by simp [touch],?_⟩
      intro i im; have b := List.mem_of_mem_take (List.mem_toFinset.mp im)
      rcases List.mem_cons.mp b with eq|m
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert.mpr (Or.inr (seen (List.mem_toFinset.mpr (List.mem_of_mem_erase m))))
    let R (x : A) := (ih (insert x S) (touch c x L) (inv x).1 (inv x).2.1 (inv x).2.2).choose
    have spec x := (ih (insert x S) (touch c x L) (inv x).1 (inv x).2.1 (inv x).2.2).choose_spec
    let B : Finset A := match t with | none => Sᶜ ∪ (S \ L.toFinset) | some j => L[j]?.toFinset
    have pick x : x ∈ B ↔ match t with | none => x ∉ L | some j => L[j]?=some x := by
      cases t with
      | none => simp [B]; have h : x ∈ L → x ∈ S := fun m => seen (List.mem_toFinset.mpr m); tauto
      | some j => simp [B]
    refine ⟨B.biUnion (fun x => (R x).image (x::·)),?_,?_⟩
    · intro w; cases w with
      | nil => simp [Fits]
      | cons x w => simp only [mem_biUnion,mem_image,List.cons.injEq]; constructor
                    · rintro ⟨i,im,l,lm,rfl,rfl⟩
                      refine ⟨⟨(pick _).1 im,((spec _).1 l |>.1 lm).1⟩,?_⟩
                      have e := ((spec _).1 l |>.1 lm).2
                      simpa [List.toFinset_cons,union_insert] using e
                    · rintro ⟨⟨m,fit⟩,e⟩; refine ⟨x,(pick _).2 m,w,?_,rfl,rfl⟩
                      apply ((spec _).1 w).2
                      exact ⟨fit,by simpa [List.toFinset_cons,union_insert] using e⟩
    · rw [card_biUnion]; rotate_left
      · intro x _ y _ ne; apply disjoint_left.mpr; rintro w m h; obtain ⟨l,_,rfl⟩ := mem_image.mp m
        obtain ⟨v,_,eq⟩ := mem_image.mp h; exact ne (List.cons.inj eq).1.symm
      simp only [card_image_of_injective _ List.cons_injective]
      have hit {x : A} (h : x ∈ L) : (R x).card=ways (Fintype.card A) c ts S.card L.length d := by
        have hs := seen (List.mem_toFinset.mpr h); have pos := List.length_pos_of_mem h
        rw [show (R x).card=_ from (spec x).2]
        simp [touch,List.length_erase_of_mem h,hs]; congr 1; omega
      have miss {x : A} (h : x ∉ L) : (R x).card=
          ways (Fintype.card A) c ts (insert x S).card (min c (L.length+1)) d := by
        rw [show (R x).card=_ from (spec x).2]; simp [touch,List.erase_of_not_mem h]
      cases t with
      | some j => by_cases h : j < L.length
                  · simp [B,hit (List.getElem_mem h),ways,h]
                  · simp [B,ways,h]
      | none =>
        have dis : Disjoint Sᶜ (S \ L.toFinset) := disjoint_left.mpr (by
          intro i m im; exact (mem_compl.mp m) (mem_sdiff.mp im).1)
        rw [show B=Sᶜ ∪ (S \ L.toFinset) from rfl,sum_union dis,ways]
        have old : ∀ x ∈ S \ L.toFinset,
            (R x).card=ways (Fintype.card A) c ts S.card (min c (L.length+1)) d := by
          intro x m; obtain ⟨xs,no⟩ := mem_sdiff.mp m
          rw [miss (by simpa using no),insert_eq_of_mem xs]
        have fresh : ∀ x ∈ Sᶜ,
            (R x).card=ways (Fintype.card A) c ts (S.card+1) (min c (L.length+1)) d := by
          intro x m; have no := mem_compl.mp m
          rw [miss (fun h => no (seen (List.mem_toFinset.mpr h))),card_insert_of_notMem no]
        rw [sum_congr rfl old,sum_congr rfl fresh]
        simp [card_compl,card_sdiff_of_subset seen,List.toFinset_card_of_nodup nd]; omega

end RecencyWord
