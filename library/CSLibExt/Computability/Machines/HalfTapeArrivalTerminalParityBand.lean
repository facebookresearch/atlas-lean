/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Terminal cells compatible with a half-tape arrival inventory -/

@[expose] public section
namespace ArrivalBand
open Finset

/-- **Return-edge counts distinguish terminal progress from paired traversals.**
The head starts at zero, has maximum visited address $m$ and ends at $t$. Edge $i$ has $c_i$
leftward moves and one additional rightward move exactly if $i < t$. Above the
endpoint every edge below $m$ must still be used. This is the edge-traffic
representation of an open excursion; edge $m$ has zero traffic.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed head moves. The open traffic convention is local. Defined here. -/
def legal (m t : Nat) (c : Nat → Nat) := t ≤ m ∧ c m=0 ∧ ∀ i, t ≤ i → i < m → 0 < c i

/-- **Count arrivals at a cell without counting the initial placement at zero.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
addressed cells. The local-time observation is local. Defined here. -/
def visits (t : Nat) (c : Nat → Nat) (i : Nat) :=
  (if i=0 then 0 else c (i-1))+c i+(if 0 < i ∧ i ≤ t then 1 else 0)

/-- **Changing the terminal cell changes alternating edge counts between the endpoints.**
Given a lawful reference with endpoint $q$, test any lower candidate $t$ of the
same parity. On edges between the two endpoints, the return count grows by one
on the parity opposite $t$ and stays unchanged on the other parity. There is a
realization exactly when the unchanged intervening edges all have positive
leftward traffic in the reference ($c_i>0$). The new return counts are forced through the last
address. In the other direction every larger endpoint of the same parity, up to the farthest
visited cell, is possible: hence the endpoint fiber has no holes in its parity class.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies unit moves. The terminal band and forced edge correction are local. Proved here. -/
theorem band (m q t : Nat) (c : Nat → Nat) (base : legal m q c)
    (low : t ≤ q) (par : t % 2 = q % 2) :
    let h := fun i => if t ≤ i ∧ i < q ∧ i%2 ≠ t%2 then 1 else 0
    let fit := fun k d => legal m k d ∧ ∀ i ≤ m,visits k d i=visits q c i
    ((∃ d,fit t d) ↔ ∀ i, t ≤ i → i < q → i%2=t%2 → 0 < c i) ∧
      (∀ d,fit t d → ∀ i ≤ m,d i=c i+h i) ∧
      (∀ z,q ≤ z → z ≤ m → z%2=q%2 → ∃ d,fit z d) ∧
      ∀ z d,fit z d → z%2=q%2 := by
  intro h fit
  have shift (a b : Nat) (le : a ≤ b) (mod : a%2=b%2) (v : Nat → Nat) i :
      let inc := fun k => if a ≤ k ∧ k < b ∧ k%2 ≠ a%2 then 1 else 0
      visits a (fun k => v k+inc k) i=visits b v i := by
    intro inc; dsimp [visits,inc]; split_ifs <;> omega
  have same k (a b : Nat → Nat) (eq : ∀ i ≤ m,visits k a i=visits k b i) i (hi : i ≤ m) :
      a i=b i := by
    induction i with
    | zero => simpa [visits] using eq 0 hi
    | succ i ih => have e := eq (i+1) hi
                   simp only [visits,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one] at e
                   rw [ih (by omega)] at e; omega
  have unique d (ok : fit t d) i (im : i ≤ m) : d i=c i+h i := same t d _
    (fun j jm => (ok.2 j jm).trans (shift t q low par c j).symm) i im
  have counted k (d : Nat → Nat) (ok : legal m k d) :
      (∑ i ∈ range (m+1),visits k d i)=2*(∑ i ∈ range m,d i)+k := by
    let f := fun i : Nat => if i=0 then 0 else d (i-1)
    have prev : (∑ i ∈ range (m+1),f i)=∑ i ∈ range m,d i := by rw [sum_range_succ']; simp [f]
    have direct : (∑ i ∈ range (m+1),if 0 < i ∧ i  ≤  k then 1 else 0)=k := by
      rw [sum_range_succ']; simp only [Nat.zero_lt_succ,Nat.succ_le_iff,true_and,Nat.lt_irrefl,
        false_and,ite_false,add_zero]
      have e : (range m).filter (fun i => i < k)=range k := by ext j; simp; have := ok.1; omega
      rw [←sum_filter,e]; simp
    dsimp only [visits]
    rw [sum_add_distrib,sum_add_distrib,prev,direct,sum_range_succ d m,ok.2.1]; omega
  refine ⟨⟨?_,?_⟩,unique,?_,?_⟩
  · rintro ⟨d,ok⟩ i l u p; have eq := unique d ok i (by have := base.1; omega)
    have nz := ok.1.2.2 i l (by have := base.1; omega); simp [h,p] at eq; omega
  · intro live; refine ⟨fun i => c i+h i,⟨low.trans base.1,
      by simp [base.2.1,h,show ¬m < q by exact Nat.not_lt.mpr base.1],?_⟩,
      fun i _ => shift t q low par c i⟩
    intro i ti im; by_cases iq : i < q
    · by_cases e : i%2=t%2 <;> simp [h,ti,iq,e,live i ti iq]
    · exact Nat.lt_of_lt_of_le (base.2.2 i (by omega) im) (Nat.le_add_right ..)
  · intro z qz zm zp; let inc := fun i => if q ≤ i ∧ i < z ∧ i%2 ≠ q%2 then 1 else 0
    let d := fun i => c i-inc i
    have restore i (im : i ≤ m) : d i+inc i=c i := by
      dsimp only [d,inc]; split_ifs with h; · have nz := base.2.2 i h.1 (by omega); omega
      omega
    refine ⟨d,⟨zm,by simp [d,inc,base.2.1,show ¬m < z by omega],?_⟩,?_⟩
    · intro i zi im; have v := base.2.2 i (by omega) im; simp [d,inc,show ¬i < z by omega,v]
    · intro i im; rw [←shift q z qz zp.symm d i]; dsimp only [visits]; change
        (if i=0 then 0 else d (i-1)+inc (i-1))+(d i+inc i)+_= _
      rw [restore i im,restore (i-1) (by omega)]
  · intro z d obs; have eq := sum_congr rfl (fun i (im : i ∈ range (m+1)) =>
        obs.2 i (by have := mem_range.mp im; omega))
    rw [counted _ _ base,counted _ _ obs.1] at eq; omega

end ArrivalBand
