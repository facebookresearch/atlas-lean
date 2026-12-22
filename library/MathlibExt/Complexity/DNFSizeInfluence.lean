/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open scoped Classical in
/-- **Logarithmic influence bound from DNF size.** Let $f$ take signs $+1,-1$ on $n$
independent uniform bits. Its positive inputs are exactly those satisfying at least one of
$s$ terms, each term prescribing a bit value on a specified set of positions. Total influence
is the sum, over positions, of the probability that flipping that bit changes $f$. For
$s\ge1$ it is at most $4(1+\lfloor\log_2 s\rfloor)$, independently of the term widths.
When $s=0$ it vanishes.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorem 4.20, pp. 99–100, states an $O(\log s)$ total-influence bound for
DNF size $s$. The explicit bound $4(1+\lfloor\log_2 s\rfloor)$ for $s\ge1$ is proved here. -/
theorem dnf_size_influence {n s : ℕ} (J : Fin s → Finset (Fin n)) (b : Fin s → BoolCube n)
    (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (rep : ∀ x, f x = 1 ↔ ∃ t, ∀ i ∈ J t, x i = b t i) :
    boolTotalInfluence f ≤ if s = 0 then 0 else 4*((Nat.log 2 s : ℝ)+1) := by
  classical
  by_cases k : s = 0
  · subst s; have const : f = fun _ => -1 := by
      funext x; rcases hf x with h|h
      · obtain ⟨t,_⟩ := (rep x).mp h; exact Fin.elim0 t
      · exact h
    simp [const]
  simp only [k,ite_false]
  let w := Nat.log 2 s + 1
  have pos : 1 ≤ w := by dsimp [w]; omega
  have count : s ≤ 2^w := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
  have termMass (t : Fin s) :
      (𝔼 x : BoolCube n, if ∀ i ∈ J t, x i = b t i then (1:ℝ) else 0) = 1/2^(J t).card := by
    let g (i : Fin n) (u : Bool) : ℝ := if i ∈ J t → u = b t i then 1 else 0
    have satprod (x : BoolCube n) : (if ∀ i ∈ J t, x i = b t i then (1:ℝ) else 0) =
        ∏ i, g i (x i) := by
      by_cases yes : ∀ i ∈ J t, x i = b t i
      · rw [ite_eq_left yes]; symm; apply prod_eq_one; intro i _
        exact ite_eq_left (yes i)
      · have bad := yes; push Not at bad; obtain ⟨i,hi,ne⟩ := bad
        rw [ite_eq_right_iff.mpr (fun e => (yes e).elim)]
        exact (prod_eq_zero (mem_univ i) (by simp [g,hi,ne])).symm
    have single i : (∑ u : Bool, g i u) = if i ∈ J t then 1 else 2 := by
      by_cases h : i ∈ J t <;> cases e : b t i <;> norm_num [Fintype.sum_bool,g,h,e]
    simp_rw [satprod]; rw [expect_eq_sum_div_two_pow, ← Fintype.prod_sum]; simp_rw [single]
    have fac : (∏ i : Fin n, if i ∈ J t then (1:ℝ) else 2) = 2^(n-(J t).card) := by
      rw [prod_ite]; simp [filter_notMem_eq_sdiff,card_sdiff_of_subset (subset_univ _)]
    rw [fac]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [← pow_add,Nat.sub_add_cancel (by simpa using (J t).card_le_univ),one_mul]
  let width (t : Fin s) := (J t).card
  let sat (t : Fin s) (x : BoolCube n) := ∀ i ∈ J t, x i = b t i
  let cost (t : Fin s) (x : BoolCube n) : ℝ := if w < width t ∧ sat t x then width t else 0
  let piv (x : BoolCube n) (i : Fin n) : ℝ := if f x = 1 ∧ f (flipCoord x i) ≠ 1 then 1 else 0
  have flip (i : Fin n) : boolInfluence f i = 2 * 𝔼 x, piv x i := by
    rw [boolInfluence_eq_expect_ite_ne hf]
    have pt (x) : (if f (flipCoord x i) ≠ f x then (1 : ℝ) else 0) =
        piv x i + piv (flipCoord x i) i := by
      rcases hf x with h|h <;> rcases hf (flipCoord x i) with q|q <;> norm_num [piv,h,q]
    simp_rw [pt,expect_add_distrib]; rw [expect_comp_flipCoord (fun x => piv x i) i]; ring
  have nn t x : 0 ≤ cost t x := by dsimp [cost]; split <;> positivity
  have atInput (x) : (∑ i, piv x i) ≤ w + ∑ t, cost t x := by
    by_cases h : f x = 1
    · obtain ⟨t, ht⟩ := (rep x).mp h
      have off (i) (hi : i ∉ J t) : f (flipCoord x i) = 1 :=
        (rep _).mpr ⟨t, fun j hj => by
          have ne : j ≠ i := fun e => hi (e ▸ hj)
          rw [flipCoord_apply_of_ne x ne,ht _ hj]⟩
      have small : (∑ i, piv x i) ≤ width t := by
        calc _ ≤ ∑ i : Fin n, if i ∈ J t then (1 : ℝ) else 0 := sum_le_sum fun i _ => by
               by_cases hi : i ∈ J t
               · dsimp [piv]; split_ifs <;> norm_num
               · simp [piv,hi,off i hi]
             _ = _ := by simp [width]
      apply small.trans; by_cases wide : w < width t
      · have u := single_le_sum (s := univ) (fun j _ => nn j x) (mem_univ t)
        have eq : cost t x = width t := by
          simp only [cost,wide,show sat t x from ht,and_self,ite_true]
        rw [eq] at u
        linarith
      · exact le_add_of_le_of_nonneg (by exact_mod_cast not_lt.mp wide)
          (sum_nonneg fun j _ => nn j x)
    · simp only [piv,h,false_and,ite_false,sum_const_zero]
      exact add_nonneg (by positivity) (sum_nonneg fun t _ => nn t x)
  have dec (l : ℕ) (hw : w ≤ l) : (l:ℝ)/2^l ≤ (w:ℝ)/2^w := by
    induction l,hw using Nat.le_induction with
    | base => rfl
    | succ l hl ih =>
      apply le_trans _ ih; rw [pow_succ,Nat.cast_succ]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have h : (1:ℝ) ≤ l := by exact_mod_cast pos.trans hl
      nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (2:ℝ)^l by positivity)]
  have unit (t) : (𝔼 x, cost t x) ≤ (w:ℝ)/2^w := by
    by_cases wide : w < width t
    · have e x : cost t x = width t * (if sat t x then (1:ℝ) else 0) := by
        by_cases ok : sat t x <;> simp [cost,wide,ok]
      simp_rw [e]; rw [← mul_expect,show (𝔼 x, if sat t x then (1:ℝ) else 0) = _ from termMass t]
      simpa [width,div_eq_mul_inv] using dec (width t) wide.le
    · simp only [cost,wide,false_and,ite_false,Fintype.expect_const]; positivity
  have total := sum_le_sum (s := univ) (fun t _ => unit t)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  have bound : (s:ℝ)*((w:ℝ)/2^w) ≤ w := by
    rw [← mul_div_assoc]; apply (div_le_iff₀ (by positivity)).mpr
    have sc : (s:ℝ) ≤ 2^w := by exact_mod_cast count
    simpa [mul_comm] using mul_le_mul_of_nonneg_right sc (show 0 ≤ (w:ℝ) by positivity)
  have avg := expect_le_expect (s := univ) (fun x _ => atInput x)
  rw [expect_add_distrib,Fintype.expect_const] at avg
  conv_rhs at avg => rw [expect_sum_comm]
  rw [boolTotalInfluence]; simp_rw [flip, ← mul_sum, ← expect_sum_comm]
  have rwW : (w:ℝ) = Nat.log 2 s + 1 := by simp [w]
  linarith [total.trans bound]

end BooleanCube
