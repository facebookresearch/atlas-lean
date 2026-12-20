/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.FiniteSanov
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MathlibExt.InformationTheory.MethodOfTypes

namespace InformationTheory

open Finset Real

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

private theorem wordMass_le_of_entropy_ge (hn : n ≠ 0) (w : Fin n → α)
    (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (qn : ∑ a, q a = 1) {R : ℝ}
    (hR : R ≤ ∑ a, negMulLog (empirical (seqType w) a)) :
    (∏ i, q (w i)) ≤ exp (-(n : ℝ) * R) := by
  classical
  let s := seqType w
  change R ≤ ∑ a, negMulLog (empirical s a) at hR
  rw [prod_apply_eq_prod_pow]
  change (∏ a, q a ^ (s : Multiset α).count a) ≤ _
  by_cases hs : ∀ a, 0 < (s : Multiset α).count a → 0 < q a
  · have atom (a : α) : empirical s a - q a ≤
        empirical s a * log (empirical s a / q a) := by
      rcases (empirical_nonneg s a).eq_or_lt with h | h
      · simpa [← h] using neg_nonpos.mpr (hq a)
      · have hqa := hs a ((empirical_pos_iff hn s a).mp h)
        have hlog := mul_le_mul_of_nonneg_left
          (log_le_sub_one_of_pos (div_pos hqa h)) h.le
        simp only [log_div hqa.ne' h.ne', mul_sub, mul_one,
          mul_div_cancel₀ _ h.ne'] at hlog
        rw [log_div h.ne' hqa.ne']
        nlinarith
    have hd := sum_le_sum (s := (univ : Finset α)) (fun a _ => atom a)
    rw [sum_sub_distrib, sum_empirical hn, qn, sub_self] at hd
    rw [prod_pow_count_eq_exp hn s hs]
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith)
      (neg_nonpos.mpr (Nat.cast_nonneg n)))
  · push Not at hs
    obtain ⟨a, ha, hqa⟩ := hs
    have hz : q a ^ (s : Multiset α).count a = 0 := by
      rw [le_antisymm hqa (hq a), zero_pow ha.ne']
    rw [prod_eq_zero (mem_univ a) hz]
    exact (exp_pos _).le

/-- **Size and excluded mass of a low-empirical-entropy dictionary.**
Take all words of positive length `n` with empirical entropy strictly below `R` nats.
Their number is
at most `(n+1)^|α| exp(nR)`. For any iid source law `p`, the probability of the
complement, including words exactly at the threshold, is at most
`(exp(-R) (∑ a, √(p a))²)^n`. The dictionary does not depend on `p`.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author
edition of August 16, 2024, Exercise III.24(a), p. 335, asks for the dictionary size
bound for positive rates. The counting proof and the square-root change-of-measure
bound for the excluded mass are given here. No optimal error exponent is asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem empirical_entropy_dictionary (α : Type*) [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : n ≠ 0) (R : ℝ) :
    let T := univ.filter fun w : Fin n → α =>
      (∑ a, negMulLog (empirical (seqType w) a)) < R
    (T.card : ℝ) ≤ ((n : ℝ) + 1) ^ Fintype.card α * exp (n * R) ∧
      ∀ p : α → ℝ, (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
        iidProb p (univ \ T) ≤ (exp (-R) * (∑ a, √(p a)) ^ 2) ^ n := by
  classical
  intro T
  constructor
  · let Γ : Set (α → ℝ) := {v | (∑ a, negMulLog (v a)) < R}
    let S := univ.filter fun s : Sym α n => empirical s ∈ Γ
    have count (F : Finset (Fin n → α)) :
        iidProb (fun _ : α => (1 : ℝ)) F = (F.card : ℝ) := by
      simp [iidProb]
    have partition := iidProb_empirical_mem_eq_sum (n := n) (fun _ : α => (1 : ℝ)) Γ
    change iidProb (fun _ : α => (1 : ℝ)) T =
      ∑ s ∈ S, iidProb (fun _ : α => (1 : ℝ)) (typeClass s) at partition
    simp only [count] at partition
    have hs (s : Sym α n) (h : s ∈ S) :
        (typeClass s).card ≤ exp ((n : ℝ) * R) := by
      have hlt : (∑ a, negMulLog (empirical s a)) < R := (mem_filter.mp h).2
      exact (card_typeClass_le_exp hn s).trans
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg n)))
    have hcard : (S.card : ℝ) ≤ ((n : ℝ) + 1) ^ Fintype.card α := by
      exact_mod_cast (S.card_le_univ.trans (card_sym_le_pow (α := α) (n := n)))
    calc
      (T.card : ℝ) = ∑ s ∈ S, ((typeClass s).card : ℝ) := partition
      _ ≤ ∑ _s ∈ S, exp ((n : ℝ) * R) := sum_le_sum hs
      _ = (S.card : ℝ) * exp ((n : ℝ) * R) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (exp_pos _).le
  · intro p hp pn
    let Z := ∑ a, √(p a)
    have hex : ∃ a, 0 < p a := by
      by_contra! h
      have hsum := sum_nonpos (s := (univ : Finset α)) (fun a _ => h a)
      linarith
    obtain ⟨a, ha⟩ := hex
    have hz : 0 < Z := sum_pos' (fun b _ => sqrt_nonneg (p b))
      ⟨a, mem_univ a, Real.sqrt_pos.2 ha⟩
    let q := fun a => √(p a) / Z
    have hq (a : α) : 0 ≤ q a := div_nonneg (sqrt_nonneg _) hz.le
    have qn : ∑ a, q a = 1 := by
      dsimp only [q]
      rw [← sum_div, show (∑ a, √(p a)) = Z from rfl, div_self hz.ne']
    have restore (a : α) : q a ^ 2 * Z ^ 2 = p a := by
      dsimp only [q]
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hz.ne'), sq_sqrt (hp a)]
    let L := fun w : Fin n → α => ∏ i, q (w i)
    let B : Finset (Fin n → α) := univ \ T
    have point (w : Fin n → α) (hw : w ∈ B) :
        (∏ i, p (w i)) ≤ L w * (exp (-R) * Z ^ 2) ^ n := by
      have hout := (mem_sdiff.mp hw).2
      have hR : R ≤ ∑ a, negMulLog (empirical (seqType w) a) := by
        exact le_of_not_gt (fun h => hout (mem_filter.mpr ⟨mem_univ _, h⟩))
      have hword := wordMass_le_of_entropy_ge hn w q hq qn hR
      have he : exp (-(n : ℝ) * R) = exp (-R) ^ n := by
        rw [← exp_nat_mul]
        congr 1
        ring
      rw [he] at hword
      have hL : 0 ≤ L w := prod_nonneg fun i _ => hq (w i)
      calc
        (∏ i, p (w i)) = ∏ i, (q (w i) ^ 2 * Z ^ 2) :=
          prod_congr rfl fun i _ => (restore _).symm
        _ = (L w * L w) * (Z ^ 2) ^ n := by
          rw [prod_mul_distrib, prod_pow]
          simp [L, pow_two]
        _ ≤ (L w * exp (-R) ^ n) * (Z ^ 2) ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hword hL)
            (pow_nonneg (sq_nonneg Z) _)
        _ = L w * (exp (-R) * Z ^ 2) ^ n := by rw [mul_pow]; ring
    have mass : (∑ w ∈ B, L w) ≤ 1 := by
      change iidProb q B ≤ 1
      have h := iidProb_mono hq (subset_univ B)
      simpa [iidProb_univ, qn] using h
    change (∑ w ∈ B, ∏ i, p (w i)) ≤ (exp (-R) * Z ^ 2) ^ n
    calc
      _ ≤ ∑ w ∈ B, L w * (exp (-R) * Z ^ 2) ^ n := sum_le_sum point
      _ = (∑ w ∈ B, L w) * (exp (-R) * Z ^ 2) ^ n := (sum_mul ..).symm
      _ ≤ _ := mul_le_of_le_one_left (by positivity) mass

end InformationTheory
