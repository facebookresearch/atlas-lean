/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Yield interaction of two straight-line grammar edits -/

@[expose] public section
namespace YieldEdit
open Finset

/-- **A straight-line production contributes terminals plus copies of earlier yields.**
The multiplicity row counts calls to earlier variables. Their order in the production
does not affect the number of emitted terminals.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies grammar productions. The acyclic multiplicity table is local. Defined here. -/
def amount (r : (i : Nat) → Fin i → Nat) (w : Nat → Nat) (i : Nat) : Nat :=
  w i + ∑ j : Fin i,r i j*amount r w j.val
termination_by i

/-- **Adding terminals and adding references interact through two original occurrence counts.**
Insert $s$ terminal symbols at one variable and $d$ copies of a child in a later
production than that child. Each added reference carries the child's old yield plus
its share of the insertion. For root $i$, multiply this yield by $d$ and by the
number $B(i)$ of visits to the changed production, then add $s A(i)$ from the
original occurrences of the variable receiving terminals. This also applies when
the root cannot reach either edited site.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
parse yields. The two-edit interaction is local. Proved here. -/
theorem interaction (r : (i : Nat) → Fin i → Nat) (w : Nat → Nat) (u v j s d : Nat) (jv : j < v) :
    let delta := fun (a i : Nat) => if i=a then 1 else 0
    let A := amount r (delta u)
    let B := amount r (delta v)
    let new := fun (i : Nat) (k : Fin i) => r i k + (if i=v ∧ k.val=j then d else 0)
    ∀ i,amount new (fun k => w k+s*delta u k) i =
      amount r w i+s*A i+d*(amount r w j+s*A j)*B i := by
  intro delta A B new
  have pre (k : Nat) (h : k<v) : B k=0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      change amount r (delta v) k=0; rw [amount]; have z : delta v k=0 := ite_eq_right h.ne
      rw [z,zero_add]; apply sum_eq_zero; intro l _
      change r k l*B l.val=0; rw [ih l.val l.isLt (l.isLt.trans h),mul_zero]
  let t := d*(amount r w j+s*A j)
  intro i; induction i using Nat.strong_induction_on with
  | ind i ih =>
    change amount new _ i=amount r w i+s*amount r (delta u) i+t*amount r (delta v) i
    rw [amount,amount.eq_1 r w i,amount.eq_1 r (delta u) i,amount.eq_1 r (delta v) i]
    have main : (∑ k : Fin i,r i k*amount new (fun k => w k+s*delta u k) k.val)=
        (∑ k : Fin i,r i k*amount r w k.val)+s*(∑ k : Fin i,r i k*A k.val)+
        t*(∑ k : Fin i,r i k*B k.val) := by
      rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]; apply sum_congr rfl; intro k _
      rw [ih k.val k.isLt]; dsimp only [t]; ring
    have bump : (∑ k : Fin i,(if i=v ∧ k.val=j then d else 0)*
        amount new (fun k => w k+s*delta u k) k.val)=t*delta v i := by
      by_cases eq : i=v
      · subst i; let a : Fin v := ⟨j,jv⟩
        rw [sum_eq_single a]
        · change (if v=v ∧ j=j then d else 0)*amount new _ j=t*delta v v
          rw [ih j jv,pre j jv]; simp [t,delta]
        · intro k _ ne; have diff : k.val≠j := fun e => ne (Fin.ext e); simp [diff]
        · simp
      · simp [eq,delta]
    dsimp only [new] at *; simp_rw [add_mul,sum_add_distrib,main,bump]; change _=
      _+s*(delta u i+∑ k : Fin i,r i k*A k.val)+t*(delta v i+∑ k : Fin i,r i k*B k.val)
    ring

end YieldEdit
