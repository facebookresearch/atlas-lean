/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Closed-tour lengths from tape lamps -/

@[expose] public section
namespace LampTour

/-- **Neighboring edge counts determine the arrival lamp at their joint cell.**
A list gives outward traversal counts from the home end towards the far end.
The same counts return in the other direction. The left incoming edge initially
has parity false. The last bit after the list belongs to the far endpoint.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape positions. The lamp readout of an excursion profile is local. Defined here. -/
def lamps (prev : Bool) : List Nat → List Bool × Bool
  | [] => ([],prev)
  | n::xs => let p := decide (n%2=1); let (rest,last) := lamps p xs; ((prev ^^ p)::rest,last)

/-- **A traffic profile never uses a far edge beyond an unused connector.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
addressed motion. The profile predicate uses the closed-excursion edge inventory. Defined
here. -/
def linked : List Nat → Prop
  | [] => True | n::xs => linked xs ∧ (n=0 → xs.sum=0)

/-- **Decode one outward edge parity at a time from the reported lamps.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape cells. The boundary-parity decoder is local. Defined here. -/
def parity (prev : Bool) : List Bool → List Bool × Bool
  | [] => ([],prev)
  | b::bs => let p := prev ^^ b; let (rest,last) := parity p bs; (p::rest,last)

/-- **The least traffic pays two trips on even connectors that reach a more distant odd edge.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape addresses. The half-length is local. Defined here. -/
def least : List Bool → Nat
  | [] => 0 | b::bs => let r := least bs; r+(if b then 1 else if r=0 then 0 else 2)

/-- **A lamp report determines the minimum closed-tour length and every feasible longer length.**
Take a bounded half tape with at least one edge and a tour returning to its home
cell. All lamps start dark. Only arrivals after a move toggle the destination lamp,
and only final lamp bits are observed. In the closed-excursion traffic representation
a step count is twice the total outward traffic. The decoded endpoint bit must agree
with the last lamp. Subject to that
test the possible lengths start at twice the decoded minimum and increase in
steps of four. This includes the all-dark report and does not charge a connector
when no deeper odd edge needs it.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
local head motion. The lamp inverse and length spectrum are local. Proved here. -/
theorem lengths (low : List Bool) (nonempty : low ≠ []) (last : Bool) (L : Nat) :
    let p := parity false low
    (∃ x : List Nat,linked x ∧ lamps false x=(low,last) ∧ 2*x.sum=L) ↔
      p.2=last ∧ ∃ k,L=2*least p.1+4*k := by
  let bits := List.map (fun n : Nat => decide (n%2=1))
  have decode prev x bs e :
      lamps prev x=(bs,e) ↔ bits x=(parity prev bs).1 ∧ (parity prev bs).2=e := by
    induction x generalizing prev bs e with
    | nil => cases bs <;> simp [lamps,bits,parity]
    | cons n xs ih => cases bs with
      | nil => simp [lamps,bits,parity]
      | cons b bs =>
        have aux (q : Bool) : ((lamps q xs).1=bs ∧ (lamps q xs).2=e) ↔
            bits xs=(parity q bs).1 ∧ (parity q bs).2=e := by
          simpa only [Prod.ext_iff] using ih q bs e
        cases hn : decide (n%2=1) <;> cases prev <;> cases b <;>
          first
          | solve | simp [lamps,parity,bits,hn]
          | simpa [lamps,parity,bits,hn] using aux true
          | simpa [lamps,parity,bits,hn] using aux false
  have lower x (h : linked x) : least (bits x)≤x.sum ∧ (x.sum-least (bits x))%2=0 := by
    induction x with
    | nil => decide
    | cons n xs ih =>
      obtain ⟨tail,conn⟩ := h; obtain ⟨lo,even⟩ := ih tail
      change least ((decide (n%2=1))::bits xs)≤n+xs.sum ∧ _
      simp only [bits,List.map_cons,least,List.sum_cons] at *
      split_ifs <;> simp_all <;> omega
  have attain bs : ∃ x : List Nat,linked x ∧ bits x=bs ∧ x.sum=least bs := by
    induction bs with
    | nil => exact ⟨[],trivial,rfl,rfl⟩
    | cons b bs ih =>
      obtain ⟨x,ln,bitsx,sum⟩ := ih; cases b
      · by_cases z : least bs=0
        · exact ⟨0::x,⟨ln,fun _ => sum.trans z⟩,congrArg (false::·) bitsx,by simp [least,z,sum]⟩
        · exact ⟨2::x,⟨ln,by omega⟩,congrArg (false::·) bitsx,by simp [least,z,sum,Nat.add_comm]⟩
      · exact ⟨1::x,⟨ln,by omega⟩,congrArg (true::·) bitsx,by simp [least,sum,Nat.add_comm]⟩
  intro p; constructor
  · rintro ⟨x,ln,obs,rfl⟩; obtain ⟨px,l⟩ := (decode ..).1 obs
    obtain ⟨lo,even⟩ := lower _ ln; rw [←px]; exact ⟨l,(x.sum-least (bits x))/2,by omega⟩
  · rintro ⟨lastOk,k,rfl⟩; obtain ⟨x,ln,bx,sx⟩ := attain p.1
    cases x with
    | nil => cases low <;> simp_all [p,parity,bits]
    | cons n xs =>
      refine ⟨(n+2*k)::xs,⟨ln.1,fun z => ln.2 (by omega)⟩,(decode ..).2 ⟨?_,lastOk⟩,?_⟩
      · rw [←bx]; simp only [bits,List.map_cons,show (n+2*k)%2=n%2 by omega]
      · simp only [List.sum_cons] at sx ⊢; omega

end LampTour
