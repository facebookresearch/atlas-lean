/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # Seek energies with one unread time correction per window length -/

@[expose] public section
namespace SeekLag
open Finset

/-- **A window reports the square of its total monotone displacement.**
Equal duration windows share one additive meter correction, which may differ
between durations. Thus fits compare differences from the first window of the
same duration.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape positions. The duration-dependent energy model is local. Defined here. -/
def energy (x : Nat → ℚ) (i k : Nat) := (∑ j ∈ range k,x (i+j))^2

/-- **Three window durations settle calibration for every longer window.**
For two strictly increasing traces, represented by their positive increments,
suppose that the one-, two- and three-leg energy discrepancies depend only on
the duration. Then this holds at *all* durations. Moreover the increments
coincide everywhere or both streams follow the same constant-coefficient
recurrence of order at most two. A trace escaping every such recurrence is
therefore fully identified even with three unknown meter corrections.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
addressed tape moves. The duration-floor rigidity theorem is local. Proved here. -/
theorem rigid (x y : Nat → ℚ) (pos : ∀ i, 0 < x i ∧ 0 < y i) :
    let flat := fun k => ∀ i,energy x i k-energy y i k=energy x 0 k-energy y 0 k
    (flat 1 ∧ flat 2 ∧ flat 3) → (∀ k,flat k) ∧ (x=y ∨ ∃ a b : ℚ,∀ i,
      x (i+2)=a*x i+b*x (i+1) ∧ y (i+2)=a*y i+b*y (i+1)) := by
  intro flat ⟨first,second,third⟩
  let dot := fun i j => x i*x j-y i*y j
  have near i : dot i i=dot 0 0 := by simpa [dot,energy,pow_two] using first i
  have next i : dot i (i+1)=dot 0 1 := by
    have a:=second i; simp [energy,sum_range_succ] at a
    dsimp [dot]; have l:=near i; have r:=near (i+1); dsimp [dot] at l r
    have r₀:=near 1; dsimp [dot] at r₀; nlinarith only [a,l,r,r₀]
  have far i : dot i (i+2)=dot 0 2 := by
    have a:=third i; simp [energy,sum_range_succ] at a
    have h:=next i; have j:=next (i+1); have k:=next 1
    have u:=near i; have v:=near (i+1); have w:=near (i+2); have g:=near 1; have e:=near 2
    dsimp [dot] at *; nlinarith only [a,h,j,k,u,v,w,g,e]
  by_cases zero : dot 0 0=0
  · have eq : x=y := by
      funext i; have h:=(near i).trans zero; dsimp [dot] at h
      have p : (x i-y i)*(x i+y i)=0 := by nlinarith only [h]
      exact sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_right (add_pos (pos i).1 (pos i).2).ne')
    subst y; exact ⟨fun k i => by simp,Or.inl rfl⟩
  let c:=dot 0 0; let d:=dot 0 1; let e:=dot 0 2
  let det:=c^2-d^2
  have gram i : det= -(x i*y (i+1)-x (i+1)*y i)^2 := by
    have diag : c*c-d*d=dot i i*dot (i+1) (i+1)-dot i (i+1)*dot i (i+1) := by
      rw [near i,near (i+1),next i]
    dsimp [det]; rw [pow_two,pow_two,diag]; dsimp [dot]; ring
  have recur : ∃ a b : ℚ,∀ i,x (i+2)=a*x i+b*x (i+1) ∧ y (i+2)=a*y i+b*y (i+1) := by
    by_cases dz : det=0
    · have equal i : x (i+1)=x i ∧ y (i+1)=y i := by
        have g:=gram i; rw [dz] at g; have cross : x i*y (i+1)=x (i+1)*y i := by nlinarith
        let r:=x (i+1)/x i; have rpos : 0<r := div_pos (pos _).1 (pos _).1
        have a : x (i+1)=r*x i := (div_mul_cancel₀ _ (pos _).1.ne').symm
        have b : y (i+1)=r*y i := by
          apply mul_left_cancel₀ (pos i).1.ne'; rw [a] at cross; linear_combination cross
        have h:=(near (i+1)).trans (near i).symm; dsimp [dot] at h; rw [a,b] at h
        have prod : (r-1)*(r+1)*dot i i=0 := by dsimp [dot]; linear_combination h
        have z := (mul_eq_zero.mp prod).resolve_right ((near i) ▸ zero)
        have rr := (mul_eq_zero.mp z).resolve_right (by linarith : r+1≠0)
        exact ⟨by simpa [sub_eq_zero.mp rr] using a,by simpa [sub_eq_zero.mp rr] using b⟩
      exact ⟨0,1,fun i => by simpa using equal (i+1)⟩
    · let a:=(c*e-d^2)/det; let b:=(c*d-d*e)/det
      have l : a*c+b*d=e := by dsimp [a,b]; field_simp [dz]; dsimp [det]; ring
      have r : a*d+b*c=d := by dsimp [a,b]; field_simp [dz]; dsimp [det]; ring
      refine ⟨a,b,?_⟩; intro i
      let X:=x (i+2)-a*x i-b*x (i+1); let Y:=y (i+2)-a*y i-b*y (i+1)
      have o : x i*X-y i*Y=0 := by
        change a*dot 0 0+b*dot 0 1=dot 0 2 at l
        rw [←near i,←next i,←far i] at l; dsimp [dot,X,Y] at *; linear_combination -l
      have p : x (i+1)*X-y (i+1)*Y=0 := by
        change a*dot 0 1+b*dot 0 0=dot 0 1 at r
        conv at r => lhs; rw [←next i,←near (i+1)]
        conv at r => rhs; rw [←next (i+1)]
        dsimp [dot,X,Y] at *; linear_combination -r
      have den : x i*y (i+1)-x (i+1)*y i≠0 := by intro h; apply dz; simp [gram i,h]
      have eq : (x i*y (i+1)-x (i+1)*y i)*X=0 := by linear_combination y (i+1)*o-y i*p
      have Xz:=(mul_eq_zero.mp eq).resolve_left den; rw [Xz] at o
      have Yz : Y=0 := by
        rcases mul_eq_zero.mp (show y i*Y=0 by linarith only [o]) with h|h <;>
          linarith [(pos i).2]
      dsimp [X,Y] at Xz Yz; constructor <;> linarith
  refine ⟨?_,Or.inr recur⟩; obtain ⟨a,b,law⟩:=recur
  have shift i j : dot (i+1) (j+1)=dot i j := by
    have lag t k : dot (t+1) (t+1+k)=dot t (t+k) := by
      induction k using Nat.strong_induction_on with
      | ind k ih => rcases k with _|k; · simp [near]
                    rcases k with _|k; · simp [next]
                    have h:=ih k (by omega); have g:=ih (k+1) (by omega)
                    have l:=law (t+k); have r:=law (t+1+k)
                    dsimp [dot] at h g ⊢
                    rw [show t+1+(k+1+1)=t+1+k+2 by omega,show t+(k+1+1)=t+k+2 by omega,
                      r.1,r.2,l.1,l.2]
                    linear_combination a*h+b*g
    rcases le_total i j with ij|ji
    · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le ij; simpa [Nat.add_right_comm] using lag i k
    · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le ji
      have h:=lag j k; dsimp [dot] at h ⊢; simpa [Nat.add_right_comm,mul_comm] using h
  have expand i k : energy x i k-energy y i k=∑ j ∈ range k,∑ t ∈ range k,dot (i+j) (i+t) := by
    simp [energy,dot,pow_two,mul_sum,sum_sub_distrib,mul_comm]
  intro k i; induction i with
  | zero => rfl
  | succ i ih =>
    rw [expand,expand] at ih ⊢
    convert ih using 1; apply sum_congr rfl; intro j _; apply sum_congr rfl; intro t _
    rw [show i+1+j=i+j+1 by omega,show i+1+t=i+t+1 by omega,shift]

/-- **Reading just one- and two-leg windows can miss an error visible at width three.**
Both competing traces have strictly positive increments, and each short window
allows its own baseline. The ambiguity is not removed by an arbitrarily long
sequence of such short observations.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape moves. This positive periodic ambiguity is local. Proved here. -/
theorem short : ∃ x y : Nat → ℚ,(∀ i,0<x i ∧ 0<y i) ∧
    (∀ i,energy x i 1-energy y i 1=1 ∧ energy x i 2-energy y i 2=9/2) ∧
    energy x 0 3-energy y 0 3≠energy x 1 3-energy y 1 3 := by
  let X := fun i : Nat => if i%4=0 then (5/4:ℚ) else if i%4=2 then 65/16 else 17/8
  let Y := fun i : Nat => if i%4=0 then (3/4:ℚ) else if i%4=2 then 63/16 else 15/8
  refine ⟨X,Y,?_,?_,?_⟩
  · intro i; dsimp [X,Y]; split_ifs <;> norm_num
  · intro i; simp [energy,sum_range_succ,X,Y]; split_ifs <;> norm_num <;> omega
  · norm_num [energy,sum_range_succ,X,Y]

end SeekLag
