/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

/-! # Circular arc lengths from all pair co-coverage readings -/

@[expose] public section
namespace CircleCover
open Finset

/-- **The kernel counts rotations of a prefix arc covering both sites at a given separation.**
Index a rotation covering the first site by its offset inside the arc. Subtract the
separation directly if possible and otherwise wrap around the circle. The separation
may equal the circumference, in which case the two tested sites coincide.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite random
choices. The arc sampling rule is local. Defined here. -/
def kernel (n k d : Nat) := ((range k).filter (fun j => (if d ≤ j then j-d else j+n-d)<k)).card

/-- **Pair readings recover the mean length and the combined masses of complementary lengths.**
A row is the weighted count of rotations covering both sites. For normalized length
masses, positive circumference and a uniform rotation conditional on each length,
divide the row by the circumference for the probability. A second difference at an
interior separation gives the combined weights there and at
the complementary length. Conversely these differences together with the mean length
determine all rows, not necessarily the individual length masses. A midpoint length
contributes twice; both zero and full length are allowed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives finite random
experiments. The inverse sampling law is local. Proved here. -/
theorem inverse (n : Nat) (pos : 0 < n) (h g : Nat → ℚ) :
    let read := fun (p : Nat → ℚ) d => ∑ k ∈ range (n+1),p k*(kernel n k d : ℚ)
    let mean := fun (p : Nat → ℚ) => ∑ k ∈ range (n+1),p k*k
    (∀ k ≤ n,∀ d ≤ n,kernel n k d=(k-d)+(k+d-n)) ∧
      ((∀ d ≤ n,read h d=read g d) ↔ mean h=mean g ∧
        ∀ j,0<j → j<n → h j+h (n-j)=g j+g (n-j)) := by
  intro read mean
  have form k (kn : k ≤ n) d (dn : d ≤ n) : kernel n k d=(k-d)+(k+d-n) := by
    let U := range k \ range (min d k); let V := range (k+d-n)
    have eq : (range k).filter (fun j => (if d ≤ j then j-d else j+n-d)<k)=U ∪ V := by
      ext j; simp only [U,V,mem_filter,mem_range,mem_union,mem_sdiff]; split_ifs <;> omega
    have dis : Disjoint U V := by apply disjoint_left.mpr; intro j jm vm; simp [U,V] at jm vm; omega
    rw [kernel,eq,card_union_of_disjoint dis,
      card_sdiff_of_subset (range_subset_range.mpr (min_le_right ..)),
      card_range,card_range,card_range]; omega
  have ends (p : Nat → ℚ) : read p 0=mean p ∧ read p n=mean p := by
    constructor <;> apply sum_congr rfl <;> intro k km <;> have bound := mem_range.mp km <;>
      rw [form k (by omega) _ (by omega)] <;> simp <;> omega
  have curve (p : Nat → ℚ) (j) (jn : j+1<n) :
      read p j-2*read p (j+1)+read p (j+2)=p (j+1)+p (n-(j+1)) := by
    have piece (k) (kn : k ≤ n) : (kernel n k j:Int)-2*kernel n k (j+1)+kernel n k (j+2)=
        (if k=j+1 then 1 else 0)+(if k=n-(j+1) then 1 else 0) := by
      rw [form k kn _ (by omega),form k kn _ (by omega),form k kn _ (by omega)]
      push_cast; split_ifs <;> omega
    have row k (m : k ∈ range (n+1)) :
        p k*(kernel n k j : ℚ)-2*(p k*kernel n k (j+1))+p k*kernel n k (j+2)=
        (if k=j+1 then p k else 0)+(if k=n-(j+1) then p k else 0) := by
      have e := piece k (by have := mem_range.mp m; omega)
      have e' : (kernel n k j:ℚ)-2*kernel n k (j+1)+kernel n k (j+2)=
          (if k=j+1 then 1 else 0)+(if k=n-(j+1) then 1 else 0) := by
        split_ifs at e ⊢ <;> exact_mod_cast e
      split_ifs at e' ⊢ <;> linear_combination p k*e'
    dsimp only [read]
    rw [mul_sum,←sum_sub_distrib,←sum_add_distrib,sum_congr rfl row,sum_add_distrib]
    simp [show j+1<n+1 by omega,show n-(j+1)<n+1 by omega]
  refine ⟨form,?_⟩; constructor
  · intro all'; refine ⟨(ends h).1.symm.trans ((all' _ (by omega)).trans (ends g).1),?_⟩
    intro j pj jn; obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pj.ne'
    rw [←curve h a jn,←curve g a jn,all' a (by omega),all' (a+1) (by omega),all' (a+2) (by omega)]
  · rintro ⟨eq,hg⟩; let D := fun d => read h d-read g d
    have z : D 0=0 := by dsimp [D]; rw [(ends h).1,(ends g).1,eq,sub_self]
    have end' : D n=0 := by dsimp [D]; rw [(ends h).2,(ends g).2,eq,sub_self]
    have flat (i) (ii : i+1<n) : D (i+2)=2*D (i+1)-D i := by
      have l := curve h i ii; have r := curve g i ii; rw [hg _ (by omega) ii] at l
      dsimp [D]; linarith
    have line (i : Nat) (inn : i ≤ n) : D i=(i:ℚ)*D 1 := by
      induction i using Nat.twoStepInduction with
      | zero => simpa using z
      | one => simp
      | more i l r => rw [flat _ (by omega),l (by omega),r (by omega)]; push_cast; ring
    have np : (n:ℚ)≠0 := by exact_mod_cast pos.ne'
    have slope : D 1=0 := (mul_eq_zero.mp ((line n le_rfl).symm.trans end')).resolve_left np
    intro i inn; exact sub_eq_zero.mp ((line i inn).trans (by rw [slope,mul_zero]))

end CircleCover
