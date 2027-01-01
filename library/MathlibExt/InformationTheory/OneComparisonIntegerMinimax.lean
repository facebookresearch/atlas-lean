/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

private theorem moments (n : ℕ) : (∑ j ∈ range n,(j:ℝ))=n*(n-1:ℝ)/2 ∧
    (∑ j ∈ range n,(j:ℝ)^2)=n*(n-1:ℝ)*(2*n-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,sum_range_succ,ih.1,ih.2]; push_cast; constructor <;> ring

/-- **A single uniform threshold has an equal-risk unbiased integer reconstruction.**
For an unknown integer $k$ from $0$ through $N$, draw $i$ uniformly from $0$ through
$N-1$ and observe whether $i<k$. Unbiasedness forces the reconstruction to jump by $N$
when the answer changes, for each fixed threshold. The estimate with low-answer value
$i-(N-1)/2$ has mean-square error $(N^2-1)/12$ at every integer. Any other unbiased
choice incurs an extra average risk equal to the mean squared change in those baseline
values, already on the first $N$ integers. Thus the constant-risk rule is uniquely minimax
among unbiased rules for this fixed uniform design ($N\ge1$).

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §24.1, p. 478 (mean-square reconstruction from scalar quantization).
Proved here: the calibrated one-comparison minimax rule and its exact excess-risk identity.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem one_comparison_integer_minimax (n : ℕ) :
    let N := n+1; let m : ℝ := N
    let A := fun (lo hi : Fin N → ℝ) (k : ℕ) (i : Fin N) => if i.val<k then hi i else lo i
    let a := fun i : Fin N => (i.val:ℝ)-(m-1)/2
    let high := fun i => a i+m
    let R := fun lo hi k => (∑ i,(A lo hi k i-k)^2)/m
    let V := (m^2-1)/12
    (∀ k≤N,(∑ i,A a high k i)=m*k ∧ R a high k=V) ∧
      ∀ lo hi,(∀ k≤N,(∑ i,A lo hi k i)=m*k) → (∀ i,hi i=lo i+m) ∧
        (∑ k : Fin N,R lo hi k.val)/m=V+(∑ i,(lo i-a i)^2)/m ∧
        ((∀ k≤N,R lo hi k≤V) ↔ lo=a) := by
  classical
  intro N m A a high R V
  let _ : NeZero N := ⟨Nat.succ_ne_zero n⟩
  have mp : 0<m := by dsimp [m,N]; positivity
  have sumA : (∑ i,a i)=0 := by
    dsimp only [a]; rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j:ℝ)-(m-1)/2) N]
    simp_rw [sum_sub_distrib]; simp [moments,m]; ring
  have sumQ : (∑ i,(a i)^2)=m*V := by
    dsimp only [a]; rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((j:ℝ)-(m-1)/2)^2) N]
    simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib]
    simp_rw [←sum_mul,←mul_sum]; simp [moments,m,V]; ring
  have err (i k : Fin N) : A a high k.val i-k.val=a (i-k) := by
    have z := Fin.intCast_val_sub_eq_sub_add_ite i k
    dsimp only [A,high,a,m]; by_cases le : k ≤ i
    · simp only [le,ite_true] at z; simp only [show ¬i.val<k.val from not_lt.mpr le,ite_false]
      have t : ((i-k).val:ℝ)=i.val-k.val+0 := by exact_mod_cast z
      rw [t]; ring
    · simp only [le,ite_false] at z; simp only [show i.val<k.val from lt_of_not_ge le,ite_true]
      have t : ((i-k).val:ℝ)=i.val-k.val+N := by exact_mod_cast z
      rw [t]; ring
  have rows (f : Fin N → ℝ) (k : Fin N) : (∑ i,f (i-k))=∑ i,f i :=
    (Equiv.subRight k).sum_comp f
  have cols (f : Fin N → ℝ) (i : Fin N) : (∑ k,f (i-k))=∑ k,f k :=
    (Equiv.subLeft i).sum_comp f
  have bench k (hk : k≤N) : (∑ i,A a high k i)=m*k ∧ R a high k=V := by
    have raw : (∑ i,(A a high k i-k))=0 ∧ (∑ i,(A a high k i-k)^2)=m*V := by
      rcases hk.eq_or_lt with rfl|lt
      · have h i : A a high N i-N=a i := by dsimp only [A,high,m]; simp [i.isLt]
        simp_rw [h]; exact ⟨sumA,sumQ⟩
      · let j : Fin N := ⟨k,lt⟩; change (∑ i,(A a high j.val i-j.val))=_ ∧ _
        have h i : A a high k i-k=a (i-j) := err i j
        change (∑ i,(A a high k i-k))=0 ∧ _; simp_rw [h]
        exact ⟨(rows a j).trans sumA,(rows (fun i => (a i)^2) j).trans sumQ⟩
    rw [sum_sub_distrib] at raw; dsimp only [R]; simpa [m] using
      (show (∑ i,A a high k i)=m*k ∧ (∑ i,(A a high k i-k)^2)/m=V from
        ⟨by have e := raw.1; simpa [m,sub_eq_zero] using e,by rw [raw.2]; field_simp⟩)
  refine ⟨bench,?_⟩; intro lo hi calib
  have jump i : hi i=lo i+m := by
    have eq j : A lo hi (i.val+1) j-A lo hi i.val j=if j=i then hi i-lo i else 0 := by
      by_cases h : j=i
      · subst j; simp [A]
      · have ne : j.val≠i.val := fun e => h (Fin.ext e)
        dsimp only [A]; split_ifs <;> first | omega | ring
    have sum := sum_congr (rfl : (univ : Finset (Fin N))=univ) fun j _ => eq j
    rw [sum_sub_distrib,calib _ (by omega),calib _ i.isLt.le] at sum; simp at sum
    linarith only [sum]
  let δ := fun i => lo i-a i
  have point (k i : Fin N) : A lo hi k.val i-k.val=a (i-k)+δ i := by
    rw [←err]; dsimp only [A,high,δ]; split_ifs <;> simp [jump]; ring
  have avg : (∑ k : Fin N,R lo hi k.val)/m=V+(∑ i,(δ i)^2)/m := by
    dsimp only [R]; simp_rw [point,add_sq,sum_add_distrib,←sum_div]
    rw [sum_add_distrib,sum_add_distrib]
    have sq k : (∑ i,a (i-k)^2)=m*V := (rows (fun i => a i^2) k).trans sumQ
    have cross : (∑ k : Fin N,∑ i,2*a (i-k)*δ i)=0 := by
      rw [sum_comm]; apply sum_eq_zero; intro i _; rw [←sum_mul,←mul_sum,cols,sumA]; ring
    simp_rw [sq,cross]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,add_zero]
    change (m*(m*V)+m*(∑ i,δ i^2))/m/m=_; field_simp [mp.ne']
  refine ⟨jump,avg,⟨?_,?_⟩⟩
  · intro best
    have z := sum_le_sum (s:=univ) fun (k : Fin N) _ => best k.val k.isLt.le
    have bound : (∑ k : Fin N,R lo hi k.val)/m≤V :=
      (div_le_iff₀ mp).mpr (by simpa [m,mul_comm] using z)
    rw [avg] at bound
    have zero : (∑ i,δ i^2)=0 := le_antisymm (by
      have le : (∑ i,δ i^2)/m≤0 := by linarith only [bound]
      have h := (div_le_iff₀ mp).mp le; simpa using h) (sum_nonneg fun i _ => sq_nonneg _)
    funext i; exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (δ i))).mp zero i (mem_univ _)))
  · rintro rfl k hk; have he : hi=high := funext jump; rw [he]; exact (bench k hk).2.le

end InformationTheory
