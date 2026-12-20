/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # First-contact inversion for a pair of independent tape heads -/

@[expose] public section
namespace MeetingKernel
open Finset

/-- **The finite-time path kernel counts all permitted move schedules with multiplicity.**
The start clock is supplied separately, so move menus can change with time. A zero
entry forbids a step. Sites can in particular be a bounded interval of tape cells.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.6, multiple heads and tapes, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
head motion. The time-dependent move counts are local. Defined here. -/
def kernel {Q : Type*} [Fintype Q] [DecidableEq Q] (K : Nat → Q → Q → Nat) (s : Nat)
    (a : Q) : Nat → Q → Nat
  | 0,b => if a=b then 1 else 0
  | n+1,b => ∑ c,kernel K s a n c*K (s+n) c b

/-- **Safe counts end at a pair of sites having made no contact, even at the starting clock.**
The two heads select transitions independently and are blocked only on common cells,
not on moves in which they pass one another without sharing a cell.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.6, multiple heads and tapes, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
multiple heads. The contact filter is local. Defined here. -/
def safe {Q : Type*} [Fintype Q] [DecidableEq Q] (A B : Nat → Q → Q → Nat) (a b : Q) :
    Nat → Q → Q → Nat
  | 0,x,y => if x≠y ∧ x=a ∧ y=b then 1 else 0
  | n+1,x,y => if x=y then 0 else ∑ i,∑ j,safe A B a b n i j*(A n i x*B n j y)

/-- **First counts register the site and clock of the first common cell.**
A pair that starts together has a first contact at clock zero. Every later first
contact is one common-cell step following a contact-free prefix.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.6, multiple heads and tapes, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
independently positioned heads. Defined here. -/
def first {Q : Type*} [Fintype Q] [DecidableEq Q] (A B : Nat → Q → Q → Nat) (a b : Q) :
    Nat → Q → Nat
  | 0,x => if x=a ∧ x=b then 1 else 0
  | n+1,x => ∑ i,∑ j,safe A B a b n i j*(A n i x*B n j x)

/-- **Ordinary one-head path counts determine all first-contact counts site by site.**
For fixed initial cells, the product of the two endpoint kernels splits into safe
pairs and disjoint first-contact terms. Each such term multiplies its first count by
the two unrestricted suffix kernels, both starting at the observed clock and cell.
On the diagonal the safe part vanishes and the same-clock suffix is the identity.
Consequently subtracting all strictly earlier first-contact contributions recovers
the current first count, including at time zero.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.6, multiple heads and tapes, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the tape-head model. The counting identity is local. Proved here. -/
theorem renewal {Q : Type*} [Fintype Q] [DecidableEq Q] (A B : Nat → Q → Q → Nat) (a b : Q) :
    let pre := fun n x y => kernel A 0 a n x*kernel B 0 b n y
    let hit := first A B a b
    let suffix := fun n t z x y => kernel A t z (n-t) x*kernel B t z (n-t) y
    (∀ n x y,pre n x y=safe A B a b n x y+
      ∑ t ∈ range (n+1),∑ z,hit t z*suffix n t z x y) ∧
      ∀ n x,hit n x=pre n x x-∑ t ∈ range n,∑ z,hit t z*suffix n t z x x := by
  classical
  intro pre hit suffix
  have product (s k) (u v x y : Q) :
      kernel A s u (k+1) x*kernel B s v (k+1) y=
        ∑ i,∑ j,(kernel A s u k i*kernel B s v k j)*(A (s+k) i x*B (s+k) j y) := by
    simp only [kernel]; rw [sum_mul]; simp only [mul_sum]; apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; ring
  have current (H : Q → Nat) (n) (x y : Q) :
      (∑ z,H z*suffix n n z x y)=if x=y then H x else 0 := by
    dsimp only [suffix]; simp only [Nat.sub_self,kernel]; by_cases eq : x=y
    · subst y; simp [mul_ite]
    · simp [mul_ite,eq,eq_comm]
  have split (n x y) : pre n x y=safe A B a b n x y+
      ∑ t ∈ range (n+1),∑ z,hit t z*suffix n t z x y := by
    induction n generalizing x y with
    | zero =>
      rw [show ∑ t ∈ range 1,∑ z,hit t z*suffix 0 t z x y=∑ z,hit 0 z*suffix 0 0 z x y by simp,
        current]
      dsimp [pre,hit,first,kernel,safe]; split_ifs <;> simp_all; grind
    | succ n ih =>
      let weight (i j : Q) := A n i x*B n j y
      have old (t) (tm : t ∈ range (n+1)) (z : Q) :
          ∑ i,∑ j,(hit t z*suffix n t z i j)*weight i j=hit t z*suffix (n+1) t z x y := by
        have le := mem_range.mp tm; dsimp only [suffix,weight]
        rw [show n+1-t=n-t+1 by omega,product,show t+(n-t)=n by omega]
        simp only [mul_sum]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
      have rearrange (F : Q → Q → Nat → Q → Nat) :
          (∑ i,∑ j,∑ t ∈ range (n+1),∑ z,F i j t z)=
            ∑ t ∈ range (n+1),∑ z,∑ i,∑ j,F i j t z := by
        calc _ = ∑ i,∑ t ∈ range (n+1),∑ j,∑ z,F i j t z := by
                    apply sum_congr rfl; intro i _; rw [sum_comm]
             _ = ∑ t ∈ range (n+1),∑ i,∑ j,∑ z,F i j t z := sum_comm
             _ = _ := by
                  apply sum_congr rfl; intro t _
                  have swap (i : Q) : (∑ j,∑ z,F i j t z)=∑ z,∑ j,F i j t z := sum_comm
                  simp_rw [swap]; rw [sum_comm]
      have turn : (∑ i,∑ j,(∑ t ∈ range (n+1),∑ z,hit t z*suffix n t z i j)*weight i j)=
          ∑ t ∈ range (n+1),∑ z,hit t z*suffix (n+1) t z x y := by
        simp only [sum_mul]; rw [rearrange]; apply sum_congr rfl; intro t tm
        exact sum_congr rfl (fun z _ => old t tm z)
      change kernel A 0 a (n+1) x*kernel B 0 b (n+1) y= _
      rw [product]; simp only [Nat.zero_add]; change (∑ i,∑ j,pre n i j*weight i j)=_
      simp only [ih,add_mul,sum_add_distrib]
      rw [turn,sum_range_succ (fun t => ∑ z,hit t z*suffix (n+1) t z x y) (n+1),current]
      by_cases e : x=y <;> simp_all [safe,hit,first,weight,Nat.add_comm]
  refine ⟨split,?_⟩; intro n x; rw [split,sum_range_succ,current]
  have z : safe A B a b n x x=0 := by cases n <;> simp [safe]
  rw [z]; simp

end MeetingKernel
