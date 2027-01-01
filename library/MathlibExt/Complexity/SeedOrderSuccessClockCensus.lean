/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # The success clock of a finite sample without replacement -/

@[expose] public section
namespace SuccessClock
open Finset

/-- **The prefix count is the number of successful positions strictly before a cut.**
The inspected positions are zero-based; positions beyond the schedule do not contribute.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes computation with
random choices. Defined here. -/
def before (S : Finset Nat) (t : Nat) := (S ∩ range t).card

/-- **A clock rings when the current inspection passes the specified number of earlier successes.**
With parameter $r$, this is the inspection of success number $r+1$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies acceptance under
randomness. Defined here. -/
abbrev rings (S : Finset Nat) (r t : Nat) := before S t≤r ∧ r<before S (t+1)

/-- **The exact inspection clock and its tail have finite binomial counts.**
Every schedule is a set of $m$ successful positions among $N$ inspections. The number of
schedules whose clock rings at zero-based $t<N$ is $\binom{t}{r}\binom{N-t-1}{m-r-1}$ when
$r<m$, and zero otherwise. At a cut $c\le N$, the number of schedules with no ring before $c$ is
$\sum_{i=0}^{\min(r,m)}\binom{c}{i}\binom{N-c}{m-i}$. The successive inspection results
are not assumed independent.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes computations whose
transitions are chosen by fair coin flips. Proved here. -/
theorem law (N m r t : Nat) (ht : t < N) : let schedules := (range N).powersetCard m
    (∀ S, rings S r t ↔ t ∈ S ∧ before S t=r) ∧
    (schedules.filter (fun S => rings S r t)).card=
      (if r<m then t.choose r*(N-(t+1)).choose (m-(r+1)) else 0) ∧
    ∀ c≤N,(schedules.filter (fun S => ∀ u<c,¬rings S r u)).card=
      ∑ i ∈ range (min r m+1),c.choose i*(N-c).choose (m-i) := by
  classical
  intro schedules
  have step (S : Finset Nat) (i : Nat) : before S (i+1)=before S i+(if i ∈ S then 1 else 0) := by
    rw [before,range_add_one]; by_cases h : i ∈ S
    · rw [inter_insert_of_mem h,card_insert_of_notMem (by simp),before,ite_eq_left h]
    · rw [inter_insert_of_notMem h,ite_eq_right h,Nat.add_zero,before]
  have point (S i) : rings S r i ↔ i ∈ S ∧ before S i=r := by
    unfold rings; rw [step]; by_cases h : i ∈ S <;> simp [h]; omega
  have tail' (S i) : (∀ j < i,¬rings S r j) ↔ before S i≤r := by
    induction i with
    | zero => simp [before]
    | succ i ih =>
      have part : (∀ j < i+1,¬rings S r j) ↔ (∀ j < i,¬rings S r j) ∧ ¬rings S r i := by
        constructor
        · intro h; exact ⟨fun j hj => h j (by omega),h i (by omega)⟩
        · rintro ⟨h,z⟩ j hj; by_cases e : j=i; · exact e ▸ z
          exact h j (by omega)
      rw [part,ih]; unfold rings; have z := step S i; split_ifs at z <;> omega
  have comb (A B : Finset Nat) (dis : Disjoint A B) (k a : Nat) :
      (((A ∪ B).powersetCard k).filter (fun S => (S ∩ A).card=a)).card=
        if a≤k then A.card.choose a*B.card.choose (k-a) else 0 := by
    let F := ((A ∪ B).powersetCard k).filter (fun S => (S ∩ A).card=a)
    by_cases ak : a≤k
    · rw [ite_eq_left ak,←card_powersetCard,←card_powersetCard,←card_product]; change F.card=_
      apply card_bij' (fun S _ => (S ∩ A,S ∩ B)) (fun q _ => q.1 ∪ q.2)
      · intro S sm; obtain ⟨m,sz⟩ := mem_filter.mp sm; obtain ⟨sub,kc⟩ := mem_powersetCard.mp m
        have cover : (S ∩ A) ∪ (S ∩ B)=S := by ext; simp only [mem_union,mem_inter]; grind
        have d : Disjoint (S ∩ A) (S ∩ B) := dis.mono inter_subset_right inter_subset_right
        have z := card_union_of_disjoint d; rw [cover,sz,kc] at z
        exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,sz⟩,
          mem_powersetCard.mpr ⟨inter_subset_right,by change (S ∩ B).card=k-a; omega⟩⟩
      · rintro ⟨x,y⟩ qm
        obtain ⟨⟨xa,xc⟩,yb,yc⟩ := (mem_product.mp qm).imp mem_powersetCard.mp mem_powersetCard.mp
        have d := dis.mono xa yb
        have eq : (x ∪ y) ∩ A=x := by ext; simp only [mem_union,mem_inter]; grind [disjoint_left]
        apply mem_filter.mpr; rw [mem_powersetCard,card_union_of_disjoint d,eq,xc,yc]
        exact ⟨⟨union_subset_union xa yb,by omega⟩,rfl⟩
      · intro S sm; have sub := (mem_powersetCard.mp (mem_filter.mp sm).1).1
        ext; simp only [mem_union,mem_inter]; grind
      · rintro ⟨x,y⟩ qm
        obtain ⟨⟨xa,_⟩,yb,_⟩ := (mem_product.mp qm).imp mem_powersetCard.mp mem_powersetCard.mp
        apply Prod.ext <;> ext <;> simp only [mem_inter,mem_union] <;> grind [disjoint_left]
    · rw [ite_eq_right ak,card_eq_zero]; apply eq_empty_iff_forall_notMem.mpr; intro S sm
      have sz := (mem_filter.mp sm).2; have kc := (mem_powersetCard.mp (mem_filter.mp sm).1).2
      have cmp : (S ∩ A).card≤S.card := card_le_card inter_subset_left; omega
  refine ⟨fun S => point S t,?_,?_⟩
  · by_cases rm : r<m; swap
    · rw [ite_eq_right rm,card_eq_zero]; apply eq_empty_iff_forall_notMem.mpr; intro S sm
      obtain ⟨z,h⟩ := mem_filter.mp sm; have k := (mem_powersetCard.mp z).2
      have low := h.2; have le : before S (t+1)≤S.card := card_le_card inter_subset_left; omega
    rw [ite_eq_left rm]; let A := range t; let B := Ico (t+1) N
    have dis : Disjoint A B := by apply disjoint_left.mpr; simp [A,B]; omega
    let T := ((A ∪ B).powersetCard (m-1)).filter (fun S => (S ∩ A).card=r)
    calc _ = T.card := by
           refine card_bij' (fun S _ => S.erase t) (fun U _ => insert t U) ?_ ?_ ?_ ?_
           · intro S sm; obtain ⟨s,h⟩ := mem_filter.mp sm; obtain ⟨sub,sz⟩ := mem_powersetCard.mp s
             obtain ⟨ts,pre⟩ := (point S t).1 h; apply mem_filter.mpr
             have eq : (S.erase t) ∩ A=S ∩ A := by ext; simp [A]
             rw [mem_powersetCard,card_erase_of_mem ts,sz,eq]; refine ⟨⟨?_,rfl⟩,pre⟩
             intro i im; have ⟨ne,has⟩ := mem_erase.mp im; have v := mem_range.mp (sub has)
             simp [A,B]; omega
           · intro U um; obtain ⟨u,pr⟩ := mem_filter.mp um; obtain ⟨sub,sz⟩ := mem_powersetCard.mp u
             have no : t ∉ U := fun m => by have := sub m; simp [A,B] at this
             have eq : (insert t U) ∩ A=U ∩ A := by ext; simp [A]
             apply mem_filter.mpr; rw [point,mem_powersetCard,card_insert_of_notMem no,sz]
             refine ⟨⟨?_,by omega⟩,mem_insert_self ..,?_⟩
             · intro i im; rcases mem_insert.mp im with rfl|h; · exact mem_range.mpr ht
               have w := sub h; simp [A,B] at w; apply mem_range.mpr; omega
             · change ((insert t U) ∩ A).card=r; rw [eq,pr]
           · intro S sm; exact insert_erase ((point S t).1 (mem_filter.mp sm).2).1
           · intro U um; have sub := (mem_powersetCard.mp (mem_filter.mp um).1).1
             exact erase_insert (a:=t) (by intro m; have := sub m; simp [A,B] at this)
         _ = _ := by
           have e := comb A B dis (m-1) r; rw [ite_eq_left (by omega)] at e
           rw [show m-(r+1)=m-1-r by omega]; simpa [T,A,B] using e
  · intro c le; let A := range c; let B := Ico c N
    have dis : Disjoint A B := by apply disjoint_left.mpr; simp [A,B]; omega
    have cover : A ∪ B=range N := by ext; simp [A,B]; omega
    have filterEq : schedules.filter (fun S => ∀ u<c,¬rings S r u)=
        schedules.filter (fun S => before S c ∈ range (min r m+1)) := by
      ext S; simp only [mem_filter,tail',mem_range]
      have v : before S c≤S.card := card_le_card inter_subset_left
      by_cases z : S ∈ schedules <;> simp [z]; have := (mem_powersetCard.mp z).2; omega
    rw [filterEq,←sum_card_fiberwise_eq_card_filter]; apply sum_congr rfl; intro i im
    have e := comb A B dis m i; rw [cover,ite_eq_left (by have := mem_range.mp im; omega)] at e
    calc _ = (((range N).powersetCard m).filter (fun S => (S ∩ range c).card=i)).card := by
           apply congrArg Finset.card; ext S
           rw [mem_filter]; constructor
           · rintro ⟨hm,hi⟩; exact mem_filter.mpr ⟨hm,hi⟩
           · intro m; exact ⟨(mem_filter.mp m).1,(mem_filter.mp m).2⟩
         _ = _ := by simpa [A,B] using e

end SuccessClock
