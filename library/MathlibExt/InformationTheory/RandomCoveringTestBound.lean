/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi

namespace InformationTheory

open Finset Real

/-- **Random covering bound for an arbitrary test set.**
Let $p$ be a finite source law, $W$ a channel to a finite alphabet and $q=pW$ its output law.
Independently of $X\sim p$, sample $M$ words independently from $q$. For any set $F$ of
input-output pairs, the probability that none of these words pairs with $X$ in $F$ is at most
$e^{-M/\gamma}$ plus the joint probability under $pW$ of being outside $F$ or having
$W(y\mid x)>\gamma q(y)$, for every $\gamma>0$. The very same random-codebook law works for
every $F$; an empty codebook misses every pair.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §25.2, proof of Theorem 25.5, pp. 498–499. For an i.i.d. block source the
proof displays the miss-probability bound with γ > M before taking a limit. Here the bound is
proved for any finite joint law, any codebook size (including zero) and every γ > 0.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem random_covering_test_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (W : X → Y → ℝ) (hp : ∀ x, 0 ≤ p x) (pn : ∑ x, p x = 1)
    (hw : ∀ x y, 0 ≤ W x y) (wn : ∀ x, ∑ y, W x y = 1) (M : ℕ) :
    let q := fun y => ∑ x, p x*W x y
    let book := fun c : Fin M → Y => ∏ i, q (c i)
    (∑ c, book c = 1) ∧ ∀ (F : X → Y → Prop) [DecidableRel F] (γ : ℝ), 0 < γ →
      (∑ x, p x*∑ c, if ∀ i, ¬F x (c i) then book c else 0) ≤ exp (-(M:ℝ)/γ) +
        ∑ x, p x*∑ y, if ¬F x y ∨ γ*q y < W x y then W x y else 0 := by
  classical
  intro q book
  have q0 y : 0 ≤ q y := sum_nonneg fun x _ => mul_nonneg (hp _) (hw _ _)
  have qn : ∑ y, q y=1 := by dsimp only [q]; rw [sum_comm]; simp_rw [← mul_sum,wn,mul_one]; exact pn
  constructor
  · dsimp only [book]; rw [← Fintype.prod_sum (fun (_ : Fin M) y => q y)]; simp [qn]
  intro F _ γ hg
  let hit := fun x => ∑ y, if F x y then q y else 0
  let good := fun x => ∑ y, if F x y ∧ W x y ≤ γ*q y then W x y else 0
  let bad := fun x => ∑ y, if ¬F x y ∨ γ*q y < W x y then W x y else 0
  have comp x : good x+bad x = 1 := by
    dsimp only [good,bad]; rw [← sum_add_distrib,← wn x]; apply sum_congr rfl; intro y _
    by_cases h : F x y <;> by_cases k : W x y ≤ γ*q y <;> simp [h,k,not_lt.mpr,lt_of_not_ge]
  have good0 x : 0 ≤ good x := sum_nonneg fun y _ => by split <;> simp [hw]
  have good1 x : good x ≤ 1 := by
    have hh : 0 ≤ bad x := sum_nonneg fun y _ => by split <;> simp [hw]
    linarith [comp x]
  have hit0 x : 0 ≤ hit x := sum_nonneg fun y _ => by split <;> simp [q0]
  have hit1 x : hit x ≤ 1 := (sum_le_sum fun y (_ : y ∈ univ) =>
    (show (if F x y then q y else 0) ≤ q y by split <;> simp [q0])).trans_eq qn
  have dh x : good x ≤ γ*hit x := by
    dsimp only [good,hit]; rw [mul_sum]; apply sum_le_sum; intro y _
    by_cases h : F x y <;> by_cases k : W x y ≤ γ*q y <;> simp [h,k,mul_nonneg hg.le (q0 y)]
  have no x : (∑ c, if ∀ i, ¬F x (c i) then book c else 0) = (1-hit x)^M := by
    let v := fun y => if F x y then 0 else q y
    have tot : (∑ y, v y)+hit x=1 := by
      dsimp only [hit,v]; rw [← sum_add_distrib,← qn]; apply sum_congr rfl; intro y _
      split <;> simp
    have eq (c : Fin M → Y) : (if ∀ i, ¬F x (c i) then book c else 0) = ∏ i, v (c i) := by
      by_cases h : ∀ i, ¬F x (c i)
      · simp [h,v,book]
      · rw [ite_eq_right h]; push Not at h; obtain ⟨i,hi⟩ := h
        exact (prod_eq_zero (mem_univ i) (by simp [v,hi])).symm
    simp_rw [eq]; rw [← Fintype.prod_sum (fun (_ : Fin M) y => v y)]
    simp [show (∑ y, v y) = 1-hit x by linarith]
  have tail x : (1-hit x)^M ≤ exp (-(M:ℝ)/γ)+bad x := by
    have hh := pow_le_pow_left₀ (sub_nonneg.mpr (hit1 x)) (one_sub_le_exp_neg (hit x)) M
    rw [← exp_nat_mul] at hh
    have u := convexOn_exp.2 (x := 0) (y := -(M:ℝ)/γ) (Set.mem_univ _) (Set.mem_univ _)
      (sub_nonneg.mpr (good1 x)) (good0 x) (sub_add_cancel 1 (good x))
    simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at u
    have e : (M:ℝ)*(-hit x) ≤ good x*(-(M:ℝ)/γ) := by
      have h := (div_le_iff₀ hg).mpr (show good x ≤ hit x*γ by rw [mul_comm]; exact dh x)
      rw [show good x*(-(M:ℝ)/γ) = -((M:ℝ)*(good x/γ)) by ring]
      linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg M)]
    linarith [hh.trans ((exp_le_exp.mpr e).trans u),comp x,
      mul_le_of_le_one_left (exp_pos (-(M:ℝ)/γ)).le (good1 x)]
  simp_rw [no]
  have h := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (tail x) (hp x)
  simpa only [mul_add,sum_add_distrib,← sum_mul,pn,one_mul,bad] using h

end InformationTheory
