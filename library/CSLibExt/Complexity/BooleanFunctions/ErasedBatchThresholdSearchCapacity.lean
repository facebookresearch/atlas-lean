/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-! # Ordered search when whole comparison batches can be erased -/

@[expose] public section
namespace ErasedBatch
open Finset

/-- **An ordered-search batch cuts the current interval into consecutive pieces.**
The lengths encode the cut positions by successive prefix sums; empty pieces allow
unused comparisons. A surviving answer chooses a piece. An announced erasure leaves
the entire interval and uses one unit of the adversary's budget.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies query transcripts.
The batch-erasure search game is local. Defined here. -/
def Wins : List Nat → Nat → Nat → Prop
  | [],_,n => n≤1
  | b::bs,e,n => (∃ a : Fin (b+1) → Nat,(∑ i,a i)=n ∧ ∀ i,Wins bs e (a i)) ∧
      (0<e → Wins bs (e-1) n)

/-- **A survival product counts the answer capacity left by one permitted erasure pattern.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives query answers. The
finite survivor products are local. Defined here. -/
def products : List Nat → Nat → Finset Nat
  | [],_ => {1}
  | b::bs,e => ((products bs e).image ((b+1)*·)) ∪ (if e=0 then ∅ else products bs (e-1))

/-- **The least surviving product is the exact rank capacity against adaptive batch erasures.**
The adversary may erase any allowed rounds, not necessarily a prefix or a suffix.
The searcher need not know the erased rounds in advance. The same capacity applies
to every starting interval of the given size, including an empty interval.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies the query model.
The robust capacity calculation is local. Proved here. -/
theorem capacity (bs : List Nat) (e n : Nat) : Wins bs e n ↔ ∀ k ∈ products bs e,n≤k := by
  have inhabited b e : (products b e).Nonempty := by
    induction b generalizing e with
    | nil => simp [products]
    | cons a b ih => obtain ⟨x,m⟩ := ih e
                     exact ⟨_,mem_union_left _ (mem_image_of_mem ((a+1)*·) m)⟩
  have split (b c n : Nat) (h : n≤b*c) : ∃ a : Fin b → Nat,(∑ i,a i)=n ∧ ∀ i,a i≤c := by
    induction b generalizing n with
    | zero =>
      have eq : n=0 := by simpa using h
      exact ⟨Fin.elim0,by simp [eq],fun i => i.elim0⟩
    | succ b ih =>
      have rest : n-min n c≤b*c := by rw [Nat.succ_mul] at h; omega
      obtain ⟨a,tot,all'⟩ := ih _ rest
      refine ⟨Fin.cons (min n c) a,?_,?_⟩
      · rw [Fin.sum_univ_succ]; simp [tot]
      · intro i; refine Fin.cases (min_le_right ..) (fun j => all' j) i
  induction bs generalizing e n with
  | nil => simp [Wins,products]
  | cons b bs ih =>
    let S := products bs e; let c := S.min' (inhabited bs e)
    have cm : c ∈ S := min'_mem ..
    constructor
    · rintro ⟨⟨a,tot,ok⟩,eras⟩ k m; rcases mem_union.mp m with left|right
      · obtain ⟨t,tm,rfl⟩ := mem_image.mp left; rw [←tot]
        calc ∑ i,a i ≤ ∑ _ : Fin (b+1),t := sum_le_sum (fun i _ => (ih ..).1 (ok i) t tm)
             _ = (b+1)*t := by simp
      · split_ifs at right with z
        · simp at right
        · exact (ih ..).1 (eras (by omega)) k right
    · intro bound; have nc : n≤(b+1)*c := bound _ (mem_union_left _ (mem_image_of_mem _ cm))
      obtain ⟨a,tot,ok⟩ := split (b+1) c n nc
      refine ⟨⟨a,tot,fun i => (ih ..).2 (fun t tm => (ok i).trans (min'_le S t tm))⟩,?_⟩
      intro pos; apply (ih ..).2; intro t tm; apply bound; apply mem_union_right
      simpa [pos.ne'] using tm

end ErasedBatch
