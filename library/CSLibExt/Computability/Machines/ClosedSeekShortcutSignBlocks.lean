/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic

/-! # Shortcut savings of a closed seek log -/

@[expose] public section
namespace SeekBlock
open Finset

/-- **A complement shortcut bypasses all legs except one in a closed log.**
By closure, the single replacement leg has the opposite displacement from the
retained one and pays the same fixed tariff. Its saving is the full charge less
twice that retained leg's gross bill.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
addressed head movement. This observation is local. Defined here. -/
def outside {I : Type*} [Fintype I] (c : ℤ) (x : I → ℤ) (i : I) :=
  (∑ j,(c+|x j|))-2*(c+|x i|)

/-- **Shortcutting a monitored pair merges its two directed displacements into one.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
tape positions. The two-leg observation is local. Defined here. -/
def joint (c u v : ℤ) := c+|u|+|v|-|u+v|

/-- **Closure couples the orientation blocks left by incomplete two-leg observations.**
Read every complementary saving in a finite closed log with more than two legs, every one
of them nonzero, and at least one two-leg saving. The dispatch tariff and every leg length are
fixed. A rival log changes sign on whole connected blocks of monitored pairs;
those blocks may be reversed together exactly when their signed displacements
sum to zero. No complete table of pairwise endpoint distances is assumed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
head moves. The partial shortcut inverse is local. Proved here. -/
theorem blocks {I : Type*} [Fintype I] (n : 2 < Fintype.card I) (E : I → I → Prop)
    (probe : ∃ i j, E i j) (c C : ℤ) (x y : I → ℤ) (closed : ∑ i, x i = 0) (nz : ∀ i, x i ≠ 0) :
    ((∑ i,y i)=0 ∧ (∀ i,outside c x i=outside C y i) ∧
      ∀ i j,E i j → joint c (x i) (x j)=joint C (y i) (y j)) ↔
      C=c ∧ ∃ f : I → Bool,(∀ i j,E i j → f i=f j) ∧
        (∀ i,y i=if f i then -x i else x i) ∧ (∑ i,if f i then x i else 0)=0 := by
  have signSum (f : I → Bool) (eq : ∀ i,y i=if f i then -x i else x i) :
      (∑ i,y i)=(∑ i,x i)-2*(∑ i,if f i then x i else 0) := by
    rw [mul_sum,←sum_sub_distrib]; apply sum_congr rfl; intro i _; rw [eq]
    cases f i <;> simp; ring
  constructor
  · rintro ⟨cy,ob,paired⟩; let T := ∑ i : I,(c+|x i|)
    let S := ∑ i : I,(C+|y i|)
    have totals : T=S := by
      have s := sum_congr (s₁:=univ) rfl (fun i _ => ob i)
      have total (a : ℤ) (v : I → ℤ) : (∑ i,outside a v i)=
          ((Fintype.card I:ℤ)-2)*(∑ i,(a+|v i|)) := by
        simp [outside,sum_sub_distrib,←mul_sum,sub_mul]
      rw [total,total] at s; have pos : 2<(Fintype.card I:ℤ) := by exact_mod_cast n
      exact mul_left_cancel₀ (by omega : (Fintype.card I:ℤ)-2≠0) s
    have gross i : c+|x i|=C+|y i| := by have h:=ob i; change T-2*_=S-2*_ at h; omega
    have chord i j (en : E i j) : c+|x i+x j|=C+|y i+y j| := by
      have p:=paired i j en; dsimp [joint] at p; have a:=gross i; have b:=gross j; omega
    let tariff := fun a b d : ℤ => a+b+d-2*max a (max b d)
    have rule a u v : tariff (a+|u|) (a+|v|) (a+|u+v|)=a := by
      dsimp [tariff]; rcases abs_choice u with h|h <;> rcases abs_choice v with e|e <;>
        rcases abs_choice (u+v) with g|g <;> have := abs_nonneg u <;> have := abs_nonneg v <;>
        have := abs_nonneg (u+v) <;> omega
    obtain ⟨a,b,edge⟩:=probe; have fee : C=c := by
      rw [←rule c (x a) (x b),gross,gross,chord _ _ edge,rule]
    subst C; simp only [add_right_inj] at gross chord
    let f := fun i => decide (y i≠x i)
    have reconstruct i : y i=if f i then -x i else x i := by
      by_cases h : y i=x i
      · simp [f,h]
      · have minus := (abs_eq_abs.mp (gross i)).resolve_left (Ne.symm h)
        simp [f,h]; omega
    refine ⟨rfl,f,?_,reconstruct,?_⟩
    · intro i j en; have adj := abs_eq_abs.mp (chord _ _ en)
      rw [reconstruct i,reconstruct j] at adj; have a:=nz i; have b:=nz j
      cases hi : f i <;> cases hj : f j <;> simp [hi,hj] at adj ⊢ <;> omega
    · have s:=signSum f reconstruct; omega
  · rintro ⟨rfl,f,agree,one,zero⟩; have len i : |y i|=|x i| := by rw [one]; cases f i <;> simp
    refine ⟨by rw [signSum f one,closed,zero]; ring,fun i => by simp [outside,len],?_⟩
    intro i j ij; dsimp [joint]; rw [len,len,one i,one j,agree i j ij]
    cases f j <;> simp only [ite_false,ite_true,Bool.false_eq_true]
    rw [show -x i + -x j = -(x i+x j) by ring,abs_neg]

end SeekBlock
