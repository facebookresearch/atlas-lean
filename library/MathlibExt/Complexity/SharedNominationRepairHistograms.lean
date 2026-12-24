/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

private theorem offCycle (v V w W : Fin 3 → ℝ) (pv : ∀ i, 0 < v i ∧ 0 < V i)
    (pw : ∀ i, 0 < w i ∧ 0 < W i)
    (row : ∀ i, ∑ j, (if i = j then 0 else v i * w j) = ∑ j, (if i = j then 0 else V i * W j))
    (col : ∀ j, ∑ i, (if i = j then 0 else v i * w j) = ∑ i, (if i = j then 0 else V i * W j)) :
    ∀ i j,i≠j → v i*w j=V i*W j := by
  let d := fun i j => if i=j then 0 else v i*w j-V i*W j
  have expand i j : d i j=(if i=j then 0 else v i*w j)-(if i=j then 0 else V i*W j) := by
    by_cases eq : i=j <;> simp [d,eq]
  have rows i : ∑ j,d i j=0 := by simp_rw [expand]; rw [sum_sub_distrib,row,sub_self]
  have cols j : ∑ i,d i j=0 := by simp_rw [expand]; rw [sum_sub_distrib,col,sub_self]
  let a := fun i => Real.log (v i)-Real.log (V i)
  let b := fun j => Real.log (w j)-Real.log (W j)
  let f := fun i j => d i j*(a i+b j)
  have sum : (∑ i,∑ j,f i j)=0 := by
    dsimp only [f]; simp only [mul_add,sum_add_distrib,←sum_mul,rows,zero_mul,zero_add]
    rw [sum_comm]; simp only [←sum_mul,cols,zero_mul,sum_const_zero]
  have logs i j : a i+b j=Real.log (v i*w j)-Real.log (V i*W j) := by
    dsimp only [a,b]; rw [Real.log_mul (pv i).1.ne' (pw j).1.ne',
      Real.log_mul (pv i).2.ne' (pw j).2.ne']; ring
  have sign i j (ne : i≠j) (diff : v i*w j≠V i*W j) : 0<f i j := by
    dsimp only [f,d]; rw [ite_eq_right ne,logs]
    rcases lt_or_gt_of_ne diff with l|l
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr l) (sub_neg.mpr (Real.log_lt_log
        (mul_pos (pv i).1 (pw j).1) l))
    · exact mul_pos (sub_pos.mpr l) (sub_pos.mpr (Real.log_lt_log (mul_pos (pv i).2 (pw j).2) l))
  have nn i j : 0≤f i j := by
    by_cases eq : i=j
    · simp [f,d,eq]
    by_cases h : v i*w j=V i*W j
    · simp [f,d,eq,h]
    exact (sign i j eq h).le
  intro i j ne; by_contra diff
  have h := (single_le_sum (s:=univ) (fun k _ => nn i k) (mem_univ j)).trans
    (single_le_sum (s:=univ) (fun l _ => sum_nonneg (fun k _ => nn l k)) (mem_univ i))
  rw [sum] at h; exact (sign i j ne diff).not_ge h

/-- **Three names separate a shared fallback from the original pair using only three histograms.**
The original two nominations are independent positive normalized laws on three names. Equal
originals are kept. Unequal originals are kept with an unknown probability strictly
between zero and one; on the remaining disagreements both are replaced by a fresh common
nomination from a third normalized law (zero probabilities allowed). Read each post-repair
marginal and the raw named probabilities of repaired or original agreements, but no ordered
unequal cells. The three histograms identify both original laws, the keep probability and
the common nomination law. Equivalently subtract each named agreement from the two marginal
bins before comparing them. The algebra even allows arbitrary real fallback weights.
A two-name experiment can have two distinct interior fits.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The shared fallback reconstruction is derived here. -/
theorem shared_nomination_repair_histograms (p q r P Q R : Fin 3 → ℝ) (k K : ℝ)
    (pk : k ∈ Ioo (0 : ℝ) 1) (pK : K ∈ Ioo (0 : ℝ) 1)
    (pos : ∀ i, 0 < p i ∧ 0 < q i ∧ 0 < P i ∧ 0 < Q i)
    (laws : (∑ i, p i) = 1 ∧ (∑ i, q i) = 1 ∧ (∑ i, P i) = 1 ∧ (∑ i, Q i) = 1) :
    let miss := fun p q : Fin 3 → ℝ => ∑ i,∑ j,if i=j then 0 else p i*q j
    let read := fun (p q r : Fin 3 → ℝ) k i =>
      (∑ j,(if i=j then 0 else (k*p i)*q j), ∑ j,(if j=i then 0 else (k*p j)*q i),
        p i*q i+(1-k)*miss p q*r i)
    (∀ i,read p q r k i=read P Q R K i) ↔ p=P ∧ q=Q ∧ k=K ∧ r=R := by
  intro miss read; constructor
  · intro obs; have h i := obs i; dsimp only [read] at h; simp only [Prod.mk.injEq] at h
    have e := offCycle (fun i => k*p i) (fun i => K*P i) q Q
      (fun i => ⟨mul_pos pk.1 (pos i).1,mul_pos pK.1 (pos i).2.2.1⟩)
      (fun i => ⟨(pos i).2.1,(pos i).2.2.2⟩) (fun i => (h i).1) (fun i => (h i).2.1)
    have common (i j : Fin 3) : q i*Q j=Q i*q j := by
      obtain ⟨l,li,lj⟩ : ∃ l : Fin 3,l≠i ∧ l≠j := by fin_cases i <;> fin_cases j <;> decide
      have a := e l i li; have b := e l j lj
      apply mul_left_cancel₀ (mul_pos pk.1 (pos l).1).ne'; linear_combination (Q j)*a-(Q i)*b
    have eq : q=Q := by
      funext i; have t := sum_congr (s₁:=univ) rfl fun j _ => common i j
      rw [←mul_sum,←mul_sum,laws.2.2.2,laws.2.1,mul_one,mul_one] at t; exact t
    subst Q; have row i : k*p i=K*P i := by
      obtain ⟨j,ij⟩ : ∃ j : Fin 3,i≠j := by fin_cases i <;> decide
      exact mul_right_cancel₀ (pos j).2.1.ne' (e i j ij)
    have kk := sum_congr (s₁:=univ) rfl fun i _ => row i
    rw [←mul_sum,←mul_sum,laws.1,laws.2.2.1,mul_one,mul_one] at kk; subst K
    have pp := funext fun i => mul_left_cancel₀ pk.1.ne' (row i); subst P
    have weight : 0<miss p q := by
      dsimp only [miss]; norm_num [Fin.sum_univ_succ]; positivity [(pos 0).1,(pos 0).2.1,
        (pos 1).1,(pos 1).2.1,(pos 2).1,(pos 2).2.1]
    exact ⟨rfl,rfl,rfl,funext fun i => mul_left_cancel₀ (mul_pos (sub_pos.mpr pk.2) weight).ne'
      (add_left_cancel (h i).2.2)⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩ _; rfl

end MathlibExt.Probability
