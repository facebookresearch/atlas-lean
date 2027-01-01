/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import CSLibExt.Algorithms.Lean.Online.ListUpdate
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.List.Sublists
import Mathlib.Tactic

/-! # Complete agreement under synchronous move-to-front requests -/

@[expose] public section
namespace RecencyJoin
open Finset Cslib.Algorithms.Lean.Online.ListUpdate

/-- **An exact request family records every ordered history with a prescribed used set.**
At positive length the first key may or may not occur again later. At zero length
only the empty used set is possible.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives the random-choice
setting. Defined here. -/
def histories {A : Type*} [DecidableEq A] (S : Finset A) : Nat → Finset (List A)
  | 0 => if S=∅ then {[]} else ∅
  | t+1 => S.biUnion fun a => ((histories S t ∪ histories (S.erase a) t).image (List.cons a))

/-- **The onto count counts request strings that use every member of a fixed alphabet.**
Its second argument is the number of keys. The empty history uses no keys.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes probabilistic
computations. Defined here. -/
def onto : Nat → Nat → Nat
  | 0,k => if k=0 then 1 else 0 | t+1,k => k*(onto t k+onto t (k-1))

/-- **Common subsequences determine the shortest coupling and its finite-time law.**
Start two move-to-front lists in different or equal orders of the same finite alphabet.
Each key occurs once in each order. Both lists receive identical requests. The least
number needed for equality is the alphabet size minus the longest common subsequence
length. For length $t$, sum the onto counts over used sets whose untouched keys have
the same induced order in both starts. Each history has equal mass under independent
uniform requests, so this counts agreement of the entire lists rather than pair costs.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives random choices. The
coupled list updates are specified here. Proved here. -/
theorem coalescence {A : Type*} [DecidableEq A] [Fintype A] (p q : List A) (nd : p.Nodup)
    (full : p.toFinset = univ) (perm : p.Perm q) (t : Nat) :
    let agrees := fun h => mtfFinal p h=mtfFinal q h
    let valid := fun S : Finset A => p.filter (· ∉ S)=q.filter (· ∉ S)
    let common := p.sublists.toFinset.filter (fun w => w.Sublist q)
    IsLeast {k | ∃ h : List A,h.length=k ∧ agrees h} (Fintype.card A-common.sup List.length) ∧
    (univ.powerset.biUnion (fun S : Finset A => (histories S t).filter agrees)).card=
      ∑ S ∈ univ.powerset,if valid S then onto t S.card else 0 := by
  classical
  intro agrees valid common
  have form (s : List A) (r : List A) (nr : r.Nodup) :
      mtfFinal r s=mtfFinal [] s++r.filter (· ∉ s) := by
    induction s generalizing r with
    | nil => simp [mtfFinal]
    | cons a s ih =>
      have na : (mtf r a).Nodup := List.nodup_cons.mpr ⟨nr.not_mem_erase, nr.erase a⟩
      rw [mtfFinal,mtfFinal,ih (mtf r a) na,ih (mtf [] a) (by simp [mtf])]
      simp only [mtf,nr.erase_eq_filter,List.erase_nil,List.filter_cons,List.filter_nil,
        List.filter_filter]
      simp only [decide_not,Bool.not_eq_eq_eq_not,Bool.not_true,decide_eq_false_iff_not,
        ite_not,List.mem_cons,not_or,Bool.decide_and,List.append_assoc,List.append_cancel_left_eq]
      by_cases h : a ∈ s <;> simp only [h,ite_true,ite_false,List.cons_append,List.nil_append,
        List.cons.injEq,true_and]
      all_goals apply List.filter_congr; intro i _
                by_cases e : i=a <;> by_cases m : i ∈ s <;> simp [e,m]
  have event (s) : agrees s ↔ valid (s.toFinset) := by
    dsimp only [agrees,valid]; rw [form s p nd,form s q (perm.nodup_iff.mp nd)]; simp
  have domain (k : Nat) (S : Finset A) (s : List A) :
      s ∈ histories S k ↔ s.length=k ∧ s.toFinset=S := by
    induction k generalizing S s with
    | zero => cases s <;> by_cases em : S=∅ <;> simp [histories,em,eq_comm]
    | succ k ih => cases s with
      | nil => simp [histories,mem_image]
      | cons a s =>
        simp only [histories,mem_biUnion,mem_image,mem_union,List.cons.injEq,List.length_cons,
          Nat.add_right_cancel_iff,List.toFinset_cons]; constructor
        · rintro ⟨i,im,u,hu,eq,rfl⟩; subst i; rcases hu with h|h <;> obtain ⟨len,ss⟩ := (ih ..).1 h
          · simp [len,ss,im]
          · simp [len,ss,im]
        · rintro ⟨len,eq⟩; have ai : a ∈ S := eq ▸ mem_insert_self ..
          refine ⟨a,ai,s,?_,rfl,rfl⟩; by_cases am : a ∈ s
          · left; apply (ih ..).2; simpa [←eq,am] using len
          · right; apply (ih ..).2; refine ⟨len,?_⟩; simp [←eq,am]
  have cnt (k) (S : Finset A) : (histories S k).card=onto k S.card := by
    induction k generalizing S with
    | zero => by_cases e : S=∅ <;> simp [histories,onto,e]
    | succ k ih =>
      rw [histories,card_biUnion]; swap
      · intro a _ b _ ne; apply disjoint_left.mpr; intro w m h
        obtain ⟨u,_,rfl⟩ := mem_image.mp m; obtain ⟨v,_,eq⟩ := mem_image.mp h
        exact ne (List.cons.inj eq.symm).1
      · have each (a) (am : a ∈ S) :
            ((histories S k ∪ histories (S.erase a) k).image (List.cons a)).card=
            onto k S.card+onto k (S.card-1) := by
          have dis : Disjoint (histories S k) (histories (S.erase a) k) := by
            apply disjoint_left.mpr; intro u um vm; have a1 := ((domain ..).1 um).2
            have a2 := ((domain ..).1 vm).2; rw [a1] at a2; exact notMem_erase a S (a2 ▸ am)
          rw [card_image_of_injective _ List.cons_injective,card_union_of_disjoint dis,ih,ih,
            card_erase_of_mem am]
        rw [sum_congr rfl each]; simp [onto]
  have order (l : List A) (nl : l.Nodup) (w : List A) (sub : w.Sublist l) : l.filter (· ∈ w)=w := by
    have sw := sub.filter (fun x => decide (x ∈ w))
    rw [List.filter_eq_self.mpr (by simp)] at sw
    symm; apply sw.eq_of_length
    rw [←List.toFinset_card_of_nodup (sub.nodup nl),←List.toFinset_card_of_nodup (nl.filter _)]
    congr 1; ext x; simp only [List.mem_toFinset,List.toFinset_filter,decide_eq_true_eq,
      mem_filter,iff_and_self]; exact fun h => sub.subset h
  have lcs (s : List A) : s ∈ common ↔ s.Sublist p ∧ s.Sublist q := by simp [common]
  obtain ⟨w,wm,mx⟩ := exists_max_image common List.length ⟨[],by simp [common]⟩
  have maxlen : common.sup List.length=w.length := le_antisymm (Finset.sup_le mx) (le_sup wm)
  obtain ⟨wp,wq⟩ := (lcs _).1 wm; let use := univ \ w.toFinset
  have hit : agrees use.toList := by
    rw [event]; dsimp [valid,use]
    simpa using (order p nd w wp).trans (order q (perm.nodup_iff.mp nd) w wq).symm
  refine ⟨⟨⟨use.toList,?_,hit⟩,?_⟩,?_⟩
  · simp [use,card_sdiff_of_subset (subset_univ _),List.toFinset_card_of_nodup (wp.nodup nd),maxlen]
  · rintro k ⟨h,rfl,eh⟩; let u := p.filter (· ∉ h); have eq := (event h).1 eh
    have same : u=q.filter (· ∉ h) := by simpa [u,valid] using eq
    have um : u ∈ common := (lcs _).2 ⟨List.filter_sublist,same ▸ List.filter_sublist⟩
    have bound := le_sup (f:=List.length) um
    have uc : u.toFinset=univ \ h.toFinset := by
      ext x; have pm : x ∈ p := List.mem_toFinset.mp (full ▸ mem_univ x); simp [u,pm]
    have z := List.toFinset_card_of_nodup (nd.filter (fun x => decide (x ∉ h)))
    change u.toFinset.card=u.length at z
    rw [uc,card_sdiff_of_subset (subset_univ _),card_univ] at z
    have := List.toFinset_card_le h; omega
  · rw [card_biUnion]; swap
    · intro S _ T _ ne; apply disjoint_left.mpr; intro w wm tm
      have eq := ((domain ..).1 (mem_filter.mp wm).1).2
      exact ne (eq.symm.trans (((domain ..).1 (mem_filter.mp tm).1).2))
    · apply sum_congr rfl; intro S _; by_cases ok : valid S
      · rw [ite_eq_left ok]; rw [←cnt]; congr 1; apply filter_true_of_mem; intro w m
        apply (event w).2; rw [((domain ..).1 m).2]; exact ok
      · rw [ite_eq_right ok,card_eq_zero]; apply filter_eq_empty_iff.mpr; intro w m eh
        apply ok; rw [←((domain ..).1 m).2]; exact (event w).1 eh

end RecencyJoin
