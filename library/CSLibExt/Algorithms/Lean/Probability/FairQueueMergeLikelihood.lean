/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Fair-coin interleaving stopped at the first empty queue -/

@[expose] public section
namespace MergeTail
open Finset

/-- **An output word records which queue supplied each successive item of a merge.**
True and false denote the two queues. Each word with the specified two populations
occurs once, regardless of whether items in different queues have equal values.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, fair probabilistic branches, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite choice
histories. The tagged queues are local. Defined here. -/
def tags : Nat → Nat → Finset (List Bool)
  | 0,n => {List.replicate n false}
  | m+1,0 => {List.replicate (m+1) true}
  | m+1,n+1 => (tags m (n+1)).image (true::·) ∪ (tags (m+1) n).image (false::·)
termination_by m n => m+n

/-- **The fair readout uses a tape bit at each clock but ignores it when a queue is empty.**
Only tapes whose length equals the initial total queue population are sampled.
Ignored terminal bits remain independent fair bits on the full sample space.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, fair probabilistic branches, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies fair binary
transitions. Defined here. -/
def run (m n : Nat) : List Bool → List Bool
  | [] => []
  | c::v => let b := if m=0 then false else if n=0 then true else c
            b::(if b then run (m-1) n v else run m (n-1) v)

/-- **The tail is the length of the final constant run, zero on the empty word.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, fair probabilistic branches, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies finite choice paths.
Defined here. -/
def tail : List Bool → Nat
  | [] => 0 | b::w => if (!b) ∈ w then tail w else w.length+1

/-- **The fair tapes for an output branch in two only while its remaining tags are all equal.**
Each element is a complete fair-bit tape of the same length as the output.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, fair probabilistic branches, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives fair transitions. The
tape fibers are local. Defined here. -/
def tapes : List Bool → Finset (List Bool)
  | [] => {[]}
  | b::w => if (!b) ∈ w then (tapes w).image (b::·) else
      (tapes w).image (true::·) ∪ (tapes w).image (false::·)

private theorem unionSize (S T : Finset (List Bool)) :
    ((S.image (true::·)) ∪ (T.image (false::·))).card=S.card+T.card := by
  rw [card_union_of_disjoint,card_image_of_injective _ List.cons_injective,
    card_image_of_injective _ List.cons_injective]
  apply disjoint_left.mpr; intro x xm xn; obtain ⟨a,_,rfl⟩ := mem_image.mp xm
  obtain ⟨b,_,e⟩ := mem_image.mp xn; simp at e

/-- **Final-run length gives the merge likelihood and the optimal uniform-law discriminator.**
A tagged output with final run $j$ has exactly $2^j$ equally likely full tapes.
Against uniform interleaving, include outputs for which the fair likelihood exceeds
the uniform one. This maximizes the signed probability difference; the stated score
clears the common denominator, including in the empty or one-queue cases.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, fair probabilistic branches, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives fair computation paths.
The merge law is local. Proved here. -/
theorem likelihood (m n : Nat) :
    let W := tags m n; let C := (m+n).choose m
    (∀ w,w ∈ W ↔ w.count true=m ∧ w.count false=n) ∧ W.card=C ∧
    (∀ w ∈ W,∀ v,v ∈ tapes w ↔ v.length=m+n ∧ run m n v=w) ∧
    (∀ w,(tapes w).card=2^(tail w)) ∧
    let delta := fun w => ((tapes w).card:ℤ)*C-2^(m+n)
    IsGreatest {v | ∃ E ⊆ W,(∑ w ∈ E,delta w)=v}
      (∑ w ∈ W.filter (fun w => 0 < delta w),delta w) := by
  intro W C
  have count (i j) : (tags i j).card=(i+j).choose i := by
    induction i,j using tags.induct with
    | case1 => simp [tags]
    | case2 => simp [tags]
    | case3 i j h k =>
      rw [tags,unionSize,h,k,show i+1+j=i+(j+1) by omega,
        show i.succ+j.succ=(i+(j+1)).succ by omega,Nat.choose_succ_succ]
  have pure (a : Bool) (v : List Bool) (h : (!a) ∉ v) : v=List.replicate (v.count a) a := by
    induction v with
    | nil => rfl
    | cons b v ih =>
      have no : (!a) ∉ v := fun m => h (List.mem_cons_of_mem _ m)
      have ne : b≠(!a) := fun z => h (List.mem_cons.mpr (Or.inl z.symm))
      have eq : b=a := by cases a <;> cases b <;> trivial
      subst b; rw [List.count_cons_self,List.replicate_succ,←ih no]
  have ok (i j) (v) : v ∈ tags i j ↔ v.count true=i ∧ v.count false=j := by
    induction i,j using tags.induct generalizing v with
    | case1 j =>
      simp only [tags,mem_singleton]; constructor
      · rintro rfl; simp [List.count_replicate]
      · rintro ⟨h,rfl⟩; exact pure false v (List.count_eq_zero.mp h)
    | case2 i =>
      simp only [tags,mem_singleton]; constructor
      · rintro rfl; simp [List.count_replicate]
      · rintro ⟨h,z⟩; exact (pure true v (List.count_eq_zero.mp z)).trans
          (congrArg (List.replicate · true) h)
    | case3 i j h k => cases v with
      | nil => simp [tags]
      | cons b v => cases b <;> simp [tags,h,k]
  have total (w : List Bool) : w.count true+w.count false=w.length := by
    induction w with | nil => rfl | cons b w ih => cases b <;> simp <;> omega
  have fibers (w v : List Bool) : v ∈ tapes w ↔
      v.length=w.length ∧ run (w.count true) (w.count false) v=w := by
    induction w generalizing v with
    | nil => cases v <;> simp [tapes,run]
    | cons b w ih => cases v with
      | nil => simp [tapes]; split_ifs <;> simp
      | cons c v =>
        by_cases ht : true ∈ w <;> by_cases hf : false ∈ w
        all_goals have t0 : (w.count true=0) ↔ true ∉ w := List.count_eq_zero
                  have f0 : (w.count false=0) ↔ false ∉ w := List.count_eq_zero
                  cases b <;> cases c <;>
                    simp [tapes,run,ht,hf,ih,t0,f0]
  have size (w) : (tapes w).card=2^(tail w) := by
    induction w with
    | nil => simp [tapes,tail]
    | cons b w ih => by_cases hit : (!b) ∈ w
                     · simp [tapes,tail,hit,card_image_of_injective _ List.cons_injective,ih]
                     · have eq := pure b w hit
                       have full (k) : tail (List.replicate k b)=k := by
                         cases k <;> simp [List.replicate_succ,tail]
                       rw [tapes,ite_eq_right hit,unionSize,ih,tail,ite_eq_right hit,Nat.pow_succ]
                       have e : tail w=w.length := by
                         calc tail w = tail (List.replicate (w.count b) b) := congrArg tail eq
                              _ = _ := by simpa only [full,List.length_replicate] using
                                            (congrArg List.length eq).symm
                       rw [e]; omega
  refine ⟨ok m n,count m n,?_,size,?_⟩
  · intro w wm v; obtain ⟨l,r⟩ := (ok ..).1 wm; rw [fibers,←total w,l,r]
  · intro delta; let win := W.filter (fun w => 0 < delta w)
    refine ⟨⟨win,filter_subset ..,rfl⟩,?_⟩; rintro v ⟨E,sub,rfl⟩
    calc _ ≤ ∑ w ∈ E,max (delta w) 0 := sum_le_sum (fun _ _ => le_max_left ..)
         _ ≤ ∑ w ∈ W,max (delta w) 0 :=
           sum_le_sum_of_subset_of_nonneg sub (by intros; exact le_max_right ..)
         _ = _ := by rw [sum_filter]; apply sum_congr rfl; intro w _; split_ifs <;> omega

/-- **The exact suffix class in a fixed queue population has a binomial count.**
Fix the sign of the final run and its positive length. Reserve that run and its
opposite predecessor tag. Among merges with the resulting total populations, the
outputs ending in this pattern are exactly the unconstrained merges of the remaining
two populations followed by that suffix. Each of their fair-tape fibers has the same
size, two raised to the final-run length.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, fair probabilistic branches, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies fair branches. The
end-run spectrum is local. Proved here. -/
theorem suffixClass (m n j : Nat) (b : Bool) (pos : 0 < j) :
    let s := (!b)::List.replicate j b
    let whole := tags (m+s.count true) (n+s.count false)
    let group := whole.filter (fun w => s <:+ w)
    group.card=(m+n).choose m ∧ ∀ w ∈ group,tail w=j ∧ (tapes w).card=2^j := by
  intro s whole group
  have mem (u : List Bool) : u++s ∈ whole ↔ u ∈ tags m n := by
    rw [(likelihood ..).1,(likelihood ..).1]; simp
  have image : group=(tags m n).image (·++s) := by
    ext w; simp only [group,mem_filter,mem_image]; constructor
    · rintro ⟨ok,⟨u,rfl⟩⟩; exact ⟨u,(mem u).1 ok,rfl⟩
    · rintro ⟨u,ok,rfl⟩; exact ⟨(mem u).2 ok,⟨u,rfl⟩⟩
  have both (c : Bool) : (!c) ∈ s := by cases c <;> cases b <;> simp [s,pos.ne']
  have last (u : List Bool) : tail (u++s)=j := by
    induction u with
    | nil =>
      have base : tail (List.replicate j b)=j := by cases j <;> simp [List.replicate_succ,tail]
      simp [s,tail,base,pos.ne']
    | cons a u ih =>
      rw [List.cons_append,tail,ite_eq_left (List.mem_append_right u (both a)),ih]
  rw [image,card_image_of_injective _ (fun _ _ h => List.append_cancel_right h)]
  refine ⟨(likelihood m n).2.1,?_⟩; intro w wm; obtain ⟨u,_,rfl⟩ := mem_image.mp wm
  exact ⟨last u,by rw [(likelihood m n).2.2.2.1,last]⟩

end MergeTail
