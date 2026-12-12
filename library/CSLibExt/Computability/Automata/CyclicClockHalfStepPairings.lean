/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Refining one cyclic clock tick into two identical half steps -/

@[expose] public section
namespace HalfClock
open Finset

/-- **A tick advances every component by one.**
For $n>0$ the tick wraps around; for $n=0$ it advances on the integers without wraparound.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
deterministic state transitions. The cyclic table is local. Defined here. -/
def tick {I : Type*} {n : Nat} (s : I × ZMod n) : I × ZMod n := (s.1,s.2+1)

/-- **A component selector and its entry offset extend by translation.**
The source is a cycle for $n>0$ and an integer track without wraparound for $n=0$.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies state tables. This componentwise representation is local. Defined here. -/
def table {I : Type*} {n : Nat} (p : I → I) (a : I → ZMod n) (s : I × ZMod n) :=
  (p s.1,s.2+a s.1)

open scoped Classical in
/-- **Square roots pair components and choose complementary offsets on the paired cycles.**
A fixed component must choose an offset whose double is one. With a given involution,
each two-component orbit instead contributes one freely chosen offset, the other
being determined. The product formula counts distinct state maps, not descriptions
up to renaming or up to cyclic shift.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
deterministic transitions. The two-tick refinement and count are local. Proved here. -/
theorem roots {I : Type*} [Fintype I] [LinearOrder I] (n : Nat) [NeZero n] :
    let root := fun (f : I × ZMod n → I × ZMod n) => ∀ s,f (f s)=tick s
    (∀ f,root f ↔ ∃ p a,f=table p a ∧ Function.Involutive p ∧ ∀ i,a i+a (p i)=1) ∧
      ∀ p : I → I,Function.Involutive p →
        let R := (univ : Finset I).filter (fun i => i ≤ p i)
        let opts := fun i : R => (univ : Finset (ZMod n)).filter (fun z => p i=i → z+z=1)
        (univ.filter (fun f : I × ZMod n → I × ZMod n => root f ∧ ∀ i,(f (i,0)).1=p i)).card=
          ∏ i : R,(opts i).card := by
  classical
  intro root
  have law (f : I × ZMod n → I × ZMod n) (h : root f) :
      f=table (fun i => (f (i,0)).1) (fun i => (f (i,0)).2) := by
    have comm (s) : f (tick s)=tick (f s) := by rw [←h s,h]
    have levels (i : I) (k : Nat) : f (i,(k : ZMod n))=((f (i,0)).1,(k : ZMod n)+(f (i,0)).2) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have v := comm (i,(k : ZMod n)); simpa [tick,ih,add_assoc,add_comm,add_left_comm] using v
    funext ⟨i,z⟩; simpa [table] using levels i z.val
  have sq (p : I → I) (a : I → ZMod n) : root (table p a) ↔
      Function.Involutive p ∧ ∀ i,a i+a (p i)=1 := by
    constructor
    · intro h; constructor
      · intro i; exact congrArg Prod.fst (h (i,0))
      · intro i; simpa [table,tick] using congrArg Prod.snd (h (i,0))
    · rintro ⟨ip,h⟩ ⟨i,z⟩; simp [table,tick,ip i,add_assoc,h]
  refine ⟨?_,?_⟩
  · intro f; constructor
    · intro h; exact ⟨_,_,law f h,(sq ..).1 (law f h ▸ h)⟩
    · rintro ⟨p,a,rfl,h⟩; exact (sq ..).2 h
  · intro p ip R opts
    let P := univ.filter (fun f : I × ZMod n → I × ZMod n => root f ∧ ∀ i,(f (i,0)).1=p i)
    let V := Fintype.piFinset opts
    let expand (v : R → ZMod n) (i : I) := if le : i ≤ p i then v ⟨i,by simp [R,le]⟩
      else 1-v ⟨p i,by simp [R,ip i,le_of_lt (lt_of_not_ge le)]⟩
    have atRep (v : R → ZMod n) (i : R) : expand v i=v i := by
      have le := (mem_filter.mp i.property).2; simp [expand,le]
    change P.card=_; rw [←Fintype.card_piFinset]; symm
    apply card_bij (fun v _ => table p (expand v))
    · intro v vm; apply mem_filter.mpr; refine ⟨mem_univ _,(sq ..).2 ⟨ip,?_⟩,fun _ => rfl⟩
      intro i; rcases lt_trichotomy i (p i) with h|h|h
      · simp [expand,ip i,h.le,h.not_ge]
      · have r : i ∈ R := by simp [R,←h]
        have a := (mem_filter.mp (Fintype.mem_piFinset.mp vm ⟨i,r⟩)).2 h.symm
        simpa [expand,←h] using a
      · simp [expand,ip i,h.le,h.not_ge]
    · intro v _ w _ e; funext i
      have eq := congrArg (fun f : I × ZMod n → I × ZMod n => (f (i,0)).2) e
      simpa [table,atRep] using eq
    · intro f fm; obtain ⟨h,k⟩ := (mem_filter.mp fm).2
      let a := fun i => (f (i,0)).2
      have e : f=table p a := by simpa only [k] using law f h
      have adds := ((sq p a).1 (e ▸ h)).2
      let v := fun i : R => a i
      refine ⟨v,Fintype.mem_piFinset.mpr ?_,?_⟩
      · intro i; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; intro eq
        simpa [v,eq] using adds i.val
      · have recov : expand v=a := by
          funext i; dsimp [expand,v]; split_ifs <;>
            first | rfl | (have eq := adds i; linear_combination -eq)
        rw [recov,e]

end HalfClock
