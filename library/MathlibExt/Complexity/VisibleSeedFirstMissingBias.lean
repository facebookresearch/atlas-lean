/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sublists
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # The first missing integer mass under deterministic observation of finite coins -/

@[expose] public section
namespace VisibleBias
open Finset

/-- **The coverage scan stops just before the first missing mass.**
The supplied sizes must be sorted for its gap interpretation. The caller supplies
the already covered total, which is zero in `resolution`; an empty list returns it unchanged.
Zero-sized entries have no effect.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, pp. 115–116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text defines acceptance
probabilities over coin outcomes. Defined here. -/
def cover : Nat → List Nat → Nat
  | n,[] => n | n,x::s => if x≤n+1 then cover (n+x) s else n

/-- **Selectable masses from an ordered list of fiber sizes are the sums of its sublists.**
Different observed labels may have equal fiber sizes; each entry may be selected once.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, pp. 115–116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies the random-coin
model. Defined here. -/
def Mass (s : List Nat) (k : Nat) := ∃ t : List Nat,t.Sublist s ∧ t.sum=k

/-- **The first missing numerator is one more than the sorted coverage scan returns.**
A postprocessor sees only the label of a finite seed. On a nonempty seed space with uniform seed
the counts below are the numerators of its acceptance probabilities; on an empty seed space only
count zero exists. Use the actual observed
labels, listed without repetition in nondecreasing order of their fiber sizes. Every
numerator through the scan total is achievable, and the next is not. All integer masses
up to the entire seed count are possible exactly when the scan covers that count.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, pp. 115–116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines randomized
acceptance. Proved here. -/
theorem resolution {Ω J : Type*} [Fintype Ω] [DecidableEq J] (obs : Ω → J) (labels : List J)
    (nd : labels.Nodup) (members : ∀ j, j ∈ labels ↔ ∃ x, obs x = j) :
    let size := fun j => (univ.filter (fun x => obs x=j)).card
    let s := labels.map size
    s.Pairwise (· ≤ ·) → let m := cover 0 s
      let possible := fun k => ∃ D : Finset J,(univ.filter (fun x => obs x ∈ D)).card=k
      (∀ k≤m,possible k) ∧ ¬possible (m+1) ∧
        ((∀ k≤Fintype.card Ω,possible k) ↔ m=Fintype.card Ω) := by
  classical
  intro size s sorted m possible
  have mass {xs : List J} (distinct : xs.Nodup) (k) : Mass (xs.map size) k ↔
      ∃ D ⊆ xs.toFinset,∑ j ∈ D,size j=k := by
    induction xs generalizing k with
    | nil => simp [Mass]
    | cons a xs ih =>
      have an := (List.nodup_cons.mp distinct).1; have rest := ih (List.nodup_cons.mp distinct).2
      constructor
      · rintro ⟨t,h,eq⟩; rw [List.map_cons,List.sublist_cons_iff] at h
        rcases h with h|⟨v,rfl,sv⟩
        · obtain ⟨D,d,e⟩ := (rest k).1 ⟨t,h,eq⟩; exact ⟨D,d.trans (by simp),e⟩
        · obtain ⟨D,d,e⟩ := (rest v.sum).1 ⟨v,sv,rfl⟩
          have no : a ∉ D := fun ha => an (List.mem_toFinset.mp (d ha))
          exact ⟨insert a D,by simp only [List.toFinset_cons]; gcongr,by simp [no,e,←eq]⟩
      · rintro ⟨D,sub,e⟩; by_cases ha : a ∈ D
        · have small : D.erase a ⊆ xs.toFinset := by intro b h; have := sub (mem_of_mem_erase h)
                                                     simp_all
          obtain ⟨v,sv,sz⟩ := (rest _).2 ⟨_,small,rfl⟩
          refine ⟨size a::v,sv.cons_cons _,?_⟩
          rw [List.sum_cons,sz,←e]; exact add_sum_erase D size ha
        · have small : D ⊆ xs.toFinset := by intro b h; have := sub h; simp_all; grind
          obtain ⟨v,sv,sz⟩ := (rest _).2 ⟨D,small,e⟩; exact ⟨v,sv.cons _,sz⟩
  have key (k) : possible k ↔ Mass s k := by
    rw [mass nd]; constructor
    · rintro ⟨D,e⟩; refine ⟨D ∩ labels.toFinset,inter_subset_right,?_⟩
      rw [sum_card_fiberwise_eq_card_filter]; convert e using 2; ext x; simp [members]
    · rintro ⟨D,_,e⟩; exact ⟨D,by rw [←sum_card_fiberwise_eq_card_filter univ D obs]; exact e⟩
  have sweep (n : Nat) (l : List Nat) (order : l.Pairwise (· ≤ ·)) :
      (∀ k≤cover n l,∃ a≤n,∃ b,Mass l b ∧ k=a+b) ∧
      ¬∃ a≤n,∃ b,Mass l b ∧ cover n l+1=a+b := by
    induction l generalizing n with
    | nil => simp [cover,Mass]
    | cons x l ih =>
      obtain ⟨lower,ord⟩ := List.pairwise_cons.mp order
      by_cases ok : x≤n+1
      · rw [cover,ite_eq_left ok]; obtain ⟨reach,gap⟩ := ih (n+x) ord
        constructor
        · intro k km; obtain ⟨a,cap,b,⟨v,sv,eq⟩,sz⟩ := reach k km; by_cases h : a≤n
          · exact ⟨a,h,b,⟨v,sv.cons _,eq⟩,sz⟩
          · exact ⟨a-x,by omega,x+b,⟨x::v,sv.cons_cons _,by simp [eq]⟩,by omega⟩
        · rintro ⟨a,cap,b,v,eq⟩; obtain ⟨z,sz,zs⟩ := v
          rcases List.sublist_cons_iff.mp sz with ss|⟨w,rfl,sw⟩
          · exact gap ⟨a,by omega,b,⟨z,ss,zs⟩,eq⟩
          · exact gap ⟨a+x,by omega,w.sum,⟨w,sw,rfl⟩,by simp at zs; omega⟩
      · rw [cover,ite_eq_right ok]; constructor
        · intro k le; exact ⟨k,le,0,⟨[],by simp,by simp⟩,by simp⟩
        · rintro ⟨a,cap,b,⟨z,sub,sz⟩,eq⟩; cases z with
          | nil => simp at sz; omega
          | cons u v => have m := sub.subset List.mem_cons_self
                        have lim : x≤u := by rcases List.mem_cons.mp m with e|e <;> grind
                        simp at sz; omega
  have claim : (∀ k≤m,∃ a≤0,∃ b,Mass s b ∧ k=a+b) ∧
      ¬∃ a≤0,∃ b,Mass s b ∧ m+1=a+b := sweep 0 s sorted
  have reach (k) (m' : k≤m) : possible k := by
    obtain ⟨a,cap,b,h,eq⟩ := claim.1 k m'; have z : a=0 := by omega
    rw [z,Nat.zero_add] at eq; exact (key k).2 (eq ▸ h)
  have gap : ¬possible (m+1) := fun h => claim.2 ⟨0,le_rfl,m+1,(key _).1 h,by simp⟩
  refine ⟨reach,gap,?_⟩; constructor
  · intro all; obtain ⟨D,sz⟩ := reach m le_rfl
    have lim : m≤Fintype.card Ω := by
      rw [←sz]; exact card_le_card (filter_subset ..)
    by_contra! bad; exact gap (all _ (by omega))
  · intro e k le; exact reach k (e ▸ le)

end VisibleBias
