/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace InformationTheory

open Finset Set

/-- **The optimal population F1 test thresholds the posterior at half its attained score.**
On a finite observation set, let $u_x,v_x\ge0$ be the joint masses of observing $x$ with
positive and negative labels, with $\sum_x(u_x+v_x)=1$ and positive prior $\pi=\sum_xu_x>0$.
Write $w_x=u_x+v_x$. An admissible rule is any $a$ with values $a_x\in[0,1]$, the probability
of accepting at $x$; its population F1 score is
$2\sum_xu_xa_x/(\pi+\sum_xw_xa_x)$. Then there is a unique real $c$ with
$\sum_x\max(u_x-cw_x,0)=c\pi$, and $0<c\le1/2$. The greatest score of an admissible rule is
$2c$. An admissible rule attains it if and only if $a_x=1$ wherever $u_x>cw_x$ and $a_x=0$
wherever $u_x<cw_x$; its values where $u_x=cw_x$ are arbitrary. In particular the
deterministic rule that accepts exactly where $u_x>cw_x$, rejecting ties, attains $2c$.

Sources: Z. C. Lipton et al., arXiv:1402.1892v2, Theorem 1 and Corollary 1 (not read;
unverified), for the threshold at half the optimal F1 score and the freedom at equality.
Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
August 16, 2024, §14.1, Table 14.1, p. 277, for the F1 score in terms of the prior and the
operating probabilities of a binary test. The uniqueness of the scalar root and the exact
characterisation of the optimal randomized rules on a finite set are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem f1_optimal_test_threshold {X : Type*} [Fintype X] (u v : X → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) (hn : ∑ x, (u x + v x) = 1)
    (hp : 0 < ∑ x, u x) :
    let π := ∑ x, u x
    let w := fun x => u x + v x
    let score := fun a : X → ℝ => (2 * ∑ x, u x * a x) / (π + ∑ x, w x * a x)
    let eqn := fun c : ℝ => (∑ x, max (u x-c*w x) 0) = c*π
    ∃ c : ℝ, eqn c ∧ (∀ d, eqn d → d=c) ∧ 0 < c ∧ c ≤ 1/2 ∧
      IsGreatest {s : ℝ | ∃ a : X → ℝ, (∀ x, a x ∈ Icc (0:ℝ) 1) ∧ score a = s} (2*c) ∧
      (∀ a : X → ℝ, (∀ x, a x ∈ Icc (0:ℝ) 1) → (score a = 2*c ↔
        ∀ x, (c*w x < u x → a x=1) ∧ (u x < c*w x → a x=0))) ∧
      score (fun x => if c*w x < u x then 1 else 0) = 2*c := by
  classical
  intro π w score eqn
  let num := fun a : X → ℝ => ∑ x, u x*a x
  let den := fun a : X → ℝ => π+∑ x,w x*a x
  have wn x : 0≤w x := add_nonneg (hu x) (hv x)
  have dp a (h : ∀ x,a x ∈ Icc (0:ℝ) 1) : 0<den a :=
    add_pos_of_pos_of_nonneg hp (sum_nonneg fun x _ => mul_nonneg (wn x) (h x).1)
  let bit := fun (s : Finset X) x => if x∈s then (1:ℝ) else 0
  have bitOk s x : bit s x ∈ Icc (0:ℝ) 1 := by dsimp only [bit];split <;> norm_num
  obtain ⟨s,_,best⟩ := (univ : Finset (Finset X)).exists_max_image
    (fun s => num (bit s)/den (bit s)) univ_nonempty
  let c := num (bit s)/den (bit s)
  have atBest : num (bit s)=c*den (bit s) := (div_mul_cancel₀ _ (dp _ (bitOk s)).ne').symm
  let g := fun x => u x-c*w x
  let S := univ.filter (fun x => 0<g x)
  have linear a : (∑ x,g x*a x)-c*π=num a-c*den a := by
    dsimp only [g,num,den];simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum];ring
  have point (a : X → ℝ) (h : ∀ x,a x ∈ Icc (0:ℝ) 1) x : g x*a x ≤ max (g x) 0 := by
    rcases le_total (g x) 0 with hx | hx
    · rw [max_eq_right hx];exact mul_nonpos_of_nonpos_of_nonneg hx (h x).1
    · rw [max_eq_left hx];exact mul_le_of_le_one_right hx (h x).2
  have top x : g x*bit S x=max (g x) 0 := by
    by_cases h : 0<g x
    · simp [bit,S,h,max_eq_left h.le]
    · simp [bit,S,h,max_eq_right (le_of_not_gt h)]
  have eqc : eqn c := by
    change (∑ x,max (g x) 0)=c*π
    have lo := sum_le_sum (s := univ) (fun x _ => point _ (bitOk s) x)
    have hi := (div_le_iff₀ (dp _ (bitOk S))).mp (best S (mem_univ _))
    change num (bit S) ≤ c*den (bit S) at hi
    have x := linear (bit S);simp_rw [top] at x
    linarith only [lo,linear (bit s),atBest,hi,x]
  have root_unique d (hd : eqn d) : d=c := by
    have anti {a b : ℝ} (h : a≤b) : (∑ x,max (u x-b*w x) 0) ≤ ∑ x,max (u x-a*w x) 0 :=
      sum_le_sum fun x _ => max_le_max_right _
        (sub_le_sub_left (mul_le_mul_of_nonneg_right h (wn x)) _)
    change (∑ x,max (u x-d*w x) 0)=d*π at hd
    change (∑ x,max (u x-c*w x) 0)=c*π at eqc
    rcases lt_trichotomy d c with h | h | h
    · have hh := anti h.le;rw [hd,eqc] at hh;exact ((mul_lt_mul_of_pos_right h hp).not_ge hh).elim
    · exact h
    · have hh := anti h.le;rw [hd,eqc] at hh;exact ((mul_lt_mul_of_pos_right h hp).not_ge hh).elim
  have optimal (a : X → ℝ) (h : ∀ x,a x ∈ Icc (0:ℝ) 1) : score a ≤ 2*c := by
    have sum := sum_le_sum (s := univ) fun x _ => point a h x
    change (∑ x,max (g x) 0)=c*π at eqc
    change 2*num a/den a ≤ 2*c;apply (div_le_iff₀ (dp a h)).mpr;nlinarith only [sum,eqc,linear a]
  have iffBest (a : X → ℝ) (h : ∀ x,a x ∈ Icc (0:ℝ) 1) : score a=2*c ↔
      ∀ x,(c*w x<u x → a x=1) ∧ (u x<c*w x → a x=0) := by
    change (∑ x,max (g x) 0)=c*π at eqc
    have eq : score a=2*c ↔ ∑ x,(max (g x) 0-g x*a x)=0 := by
      change 2*num a/den a=2*c ↔ _;rw [div_eq_iff (dp a h).ne',sum_sub_distrib,eqc]
      constructor <;> intro z <;> nlinarith only [linear a,z]
    rw [eq,sum_eq_zero_iff_of_nonneg (fun x _ => sub_nonneg.mpr (point a h x))]
    apply forall_congr';intro x
    rcases lt_trichotomy (g x) 0 with hx | hx | hx
    · have small : u x<c*w x := sub_neg.mp hx
      simp [max_eq_right hx.le,small,not_lt.mpr small.le,hx.ne]
    · have same : u x=c*w x := sub_eq_zero.mp hx;simp [hx,same]
    · have big : c*w x<u x := sub_pos.mp hx
      rw [max_eq_left hx.le];simp only [big,not_lt.mpr big.le,true_implies,false_implies,and_true]
      constructor
      · intro hzero;have z := hzero (mem_univ x)
        exact (mul_left_cancel₀ hx.ne' (by linarith : g x*a x=g x*1))
      · intro hv _;rw [hv,mul_one,sub_self]
  have sharp : score (fun x => if c*w x<u x then 1 else 0)=2*c := by
    apply (iffBest _ (fun x => by split <;> norm_num)).mpr
    intro x;constructor <;> intro hh
    · simp [hh]
    · simp [not_lt.mpr hh.le]
  have cp : 0<c := by
    have z := optimal (fun _ => 1) (by simp)
    change (2*∑ x,u x*1)/(π+∑ x,w x*1)≤2*c at z
    simp only [mul_one] at z;rw [show ∑ x,w x=1 from hn] at z
    have pos : 0 < 2*π/(π+1) := div_pos (mul_pos (by norm_num) hp) (by linarith)
    change 2*π/(π+1)≤2*c at z;linarith
  have half : c≤1/2 := by
    have n1 : num (bit s)≤π := sum_le_sum fun x _ => mul_le_of_le_one_right (hu x) (bitOk s x).2
    have n2 : num (bit s)≤∑ x,w x*bit s x := sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (by dsimp [w];linarith [hv x]) (bitOk s x).1
    change num (bit s)/den (bit s) ≤ _;apply (div_le_iff₀ (dp _ (bitOk s))).mpr
    dsimp only [den];linarith
  exact ⟨c,eqc,root_unique,cp,half,⟨⟨_,fun x => by split <;> norm_num,sharp⟩,
    fun _ ⟨a,ha,e⟩ => e ▸ optimal a ha⟩,iffBest,sharp⟩

end InformationTheory
