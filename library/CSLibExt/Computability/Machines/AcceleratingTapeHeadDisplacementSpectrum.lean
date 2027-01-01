/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.List.Count
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! # Reachable displacement of a tape head with unit speed changes -/

@[expose] public section
namespace AccelTape

/-- **A stage changes signed speed by one and moves the head by the resulting speed.**
Positive stages accelerate rightward and negative stages leftward. The output pair
contains terminal speed and total displacement from the initial address.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies elementary tape moves. The staged motion is local. Defined here. -/
def move (v : Int) : List Bool → Int × Int
  | [] => (v,0)
  | b::w => let u := if b then v+1 else v-1; let t := move u w; (t.1,u+t.2)

/-- **The triangular number sums the first nonnegative speed increases.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
tape addresses. The integer convention is local. Defined here. -/
abbrev tri (k : Nat) : Int := ((k+1).choose 2 : Nat)

private theorem tri_succ (k : Nat) : tri (k+1) = tri k + (k+1 : Nat) := by
  unfold tri
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, add_comm]

private def cross : List Bool → Nat
  | [] => 0 | b::w => cross w+(if b then w.count false else 0)

/-- **At given acceleration totals the accessible addresses form a complete parity interval.**
For $p$ rightward and $q$ leftward speed changes the final speed is $v+p-q$.
Starting from address zero the least displacement is the horizon times the initial
speed, plus the positive triangular number minus the negative triangular number,
minus $pq$. Every other allowed address is obtained by adding twice an integer
between zero and $pq$, endpoints included. Either change count may be zero.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
tape movement. The acceleration-constrained range is local. Proved here. -/
theorem spectrum (v : Int) (p q : Nat) (y z : Int) :
    let low := (p+q:Nat)*v+tri p-tri q-(p:Int)*q
    (∃ w : List Bool,w.count true=p ∧ w.count false=q ∧ move v w=(y,z)) ↔
      y=v+p-q ∧ ∃ k : Nat,k≤p*q ∧ z=low+2*k := by
  intro low
  have value (w : List Bool) (s : Int) : let P := w.count true; let Q := w.count false
      move s w=(s+P-Q,(P+Q:Nat)*s+tri P-tri Q-(P:Int)*Q+2*(cross w:Nat)) := by
    induction w generalizing s with
    | nil => simp [move,cross,tri]
    | cons b w ih => cases b <;> simp [move,ih,cross,tri_succ] <;> constructor <;> ring
  have cap (w : List Bool) : cross w≤w.count true*w.count false := by
    induction w with
    | nil => decide
    | cons b w ih => cases b <;> simp [cross,Nat.mul_succ,Nat.succ_mul] <;> omega
  have each (n P Q k : Nat) (eq : P+Q=n) (le : k≤P*Q) :
      ∃ w : List Bool,w.count true=P ∧ w.count false=Q ∧ cross w=k := by
    induction n generalizing P Q k with
    | zero => have pz : P=0 := by omega
              have qz : Q=0 := by omega
              subst P; subst Q; have kz : k=0 := by simpa using le
              exact ⟨[],by simp [cross,kz]⟩
    | succ n ih =>
      cases Q with
      | zero => have kz : k=0 := by simpa using le
                obtain ⟨w,t,f,c⟩ := ih n 0 0 (by simp) (by simp)
                exact ⟨true::w,by simp [t]; omega,by simp [f],by simp [cross,c,f,kz]⟩
      | succ Q =>
        by_cases less : k≤P*Q
        · obtain ⟨w,t,f,c⟩ := ih P Q k (by omega) less
          exact ⟨false::w,by simp [t],by simp [f],by simp [cross,c]⟩
        · cases P with
          | zero => simp at less le; omega
          | succ P =>
            have h := le; rw [Nat.succ_mul] at h
            have lower := less; simp only [Nat.succ_mul] at lower
            obtain ⟨w,t,f,c⟩ := ih P (Q+1) (k-(Q+1)) (by omega) (by omega)
            exact ⟨true::w,by simp [t],by simp [f],by simp [cross,c,f]; omega⟩
  constructor
  · rintro ⟨w,pt,qt,eq⟩; have e := value w v; simp only [pt,qt,eq,Prod.mk.injEq] at e
    exact ⟨e.1,cross w,by simpa [←pt,←qt] using cap w,e.2⟩
  · rintro ⟨rfl,k,le,rfl⟩; obtain ⟨w,pt,qt,eq⟩ := each _ p q k rfl le
    exact ⟨w,pt,qt,by simpa only [pt,qt,eq,low] using value w v⟩

end AccelTape
