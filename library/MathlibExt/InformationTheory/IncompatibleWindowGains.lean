/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Conflicting gains at widths two and three determine every resolving window length.**
Two real signal streams are read through registered consecutive sums. At length two one stream
is a positive multiple of the other at every start; the same holds at length three but with a
different positive multiplier. Neither of the two reference readouts is identically zero. Even
without an assumed period, every length-six sum in both streams must be zero and both streams
repeat every six samples. A new window with its own unknown positive gain separates them
precisely when its length is divisible by neither two nor three. This includes arbitrarily long
resolving and nonresolving designs, with the empty readout never resolving anything.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §17.2, p. 345, discusses block observations in repetition coding.
Proved here: forced periodicity and the complete follow-up design for two incompatible gains.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem incompatible_window_gains (x y : ℕ → ℝ) (a b : ℝ) (gains : 0 < a ∧ 0 < b ∧ a ≠ b) :
    let W:=fun (f : ℕ → ℝ) n i => ∑ j∈range n,f (i+j)
    let fit:=fun n c => ∀ i,W y n i=c*W x n i
    fit 2 a → fit 3 b → (∃ i,W x 2 i≠0) → (∃ i,W x 3 i≠0) →
      (∀ i,W x 6 i=0 ∧ W y 6 i=0 ∧ x (i+6)=x i ∧ y (i+6)=y i) ∧
        ∀ n : ℕ,(∃ c>0,fit n c) ↔ 2∣n ∨ 3∣n := by
  intro W fit f2 f3 h2 h3; obtain ⟨ap,bp,ne⟩:=gains
  have join f k l i : W f (k+l) i=W f k i+W f l (i+k) := by simp [W,sum_range_add,Nat.add_assoc]
  have one f i : W f 1 i=f i := by simp [W]
  have mult k c (ok : fit k c) t : fit (k*t) c := by
    induction t with
    | zero => intro i; simp [W]
    | succ t ih => intro i; rw [Nat.mul_succ,join,join,ih,ok]; ring
  have zeros i : W x 6 i=0 ∧ W y 6 i=0 := by
    have h:=mult 2 a f2 3 i; have j:=mult 3 b f3 2 i
    change W y 6 i=a*W x 6 i at h; change W y 6 i=b*W x 6 i at j
    have z : W x 6 i=0 := by apply mul_left_cancel₀ (sub_ne_zero.mpr ne); linear_combination j-h
    exact ⟨z,by rw [h,z,mul_zero]⟩
  have shift f (z : ∀ i,W f 6 i=0) i : f (i+6)=f i := by
    have h:=join f 6 1 i; have j:=join f 1 6 i; rw [z,one,zero_add] at h; rw [z,one,add_zero] at j
    exact h.symm.trans j
  have zx:=fun i=>(zeros i).1; have zy:=fun i=>(zeros i).2
  have raw c (ok : fit 1 c) : False := by
    have all n : fit n c := by simpa using mult 1 c ok n
    obtain ⟨i,hi⟩:=h2; obtain ⟨j,hj⟩:=h3
    have l : a=c := mul_right_cancel₀ hi ((f2 i).symm.trans (all 2 i))
    have r : b=c := mul_right_cancel₀ hj ((f3 j).symm.trans (all 3 j))
    exact ne (l.trans r.symm)
  have rem f (z : ∀ i,W f 6 i=0) n i : W f n i=W f (n%6) i := by
    have peel k j : W f (6*k) j=0 := by
      induction k generalizing j with
      | zero => simp [W]
      | succ k ih => rw [Nat.mul_succ,join,ih,z,add_zero]
    conv_lhs => rw [←Nat.mod_add_div n 6,join,peel,add_zero]
  refine ⟨fun i=>⟨zx i,zy i,shift _ zx i,shift _ zy i⟩,?_⟩; intro n; constructor
  · rintro ⟨c,_,ok⟩; by_contra! divs; have r : n%6=1 ∨ n%6=5 := by omega
    have h i:=ok i; simp_rw [rem y zy n,rem x zx n] at h
    rcases r with r|r
    · exact raw c (fun i=>by simpa [r] using h i)
    · apply raw c; intro i; rw [one,one]; have q:=h (i+1); rw [r] at q
      have flip f (z : ∀ i,W f 6 i=0) : W f 5 (i+1)= -f i := by
        have z0:=join f 1 5 i; change W f 6 i=_ at z0; rw [z,one] at z0; linarith
      rw [flip y zy,flip x zx] at q; linarith only [q]
  · rintro (⟨k,rfl⟩|⟨k,rfl⟩)
    · exact ⟨a,ap,mult 2 a f2 k⟩
    · exact ⟨b,bp,mult 3 b f3 k⟩

end InformationTheory
