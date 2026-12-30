/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import MathlibExt.NumberTheory.SquarefreeBinomial.Carries
public import MathlibExt.NumberTheory.SquarefreeBinomial.TupleMoment
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A moment bound for the three-cut difference

Translate by `-k` in the residue ring even for rows below `k`. For a tuple
with a singleton prime, the Chinese remainder theorem realizes this
translation on just that prime while preserving all other factors. The
sum then telescopes up to two boundary intervals.
-/

public section

open Finset

namespace MathlibExt.NumberTheory.SquarefreeBinomial

/-- Difference of the three-cut sums at `n` and its translate by `-k`
modulo `p³`, represented for positive `p` by adding `k(p³-1)`. -/
@[expose] noncomputable def residueDiff (k p n : ℕ) : ℝ :=
  cutSum p n - cutSum p (n + k * (p ^ 3 - 1))

private lemma cut_congr {p m n : ℕ} (h : m ≡ n [MOD p ^ 3]) :
    cutSum p m = cutSum p n := by
  refine sum_congr rfl fun i hi => ?_
  have ht : m % p ^ i = n % p ^ i :=
    h.of_dvd (pow_dvd_pow p (show i ≤ 3 from Nat.le_of_lt_succ (mem_Ico.mp hi).2))
  rw [← Nat.cast_pow, Int.fract_div_natCast_eq_div_natCast_mod,
    Int.fract_div_natCast_eq_div_natCast_mod, ht]

/-- On `n ≥ k` and for `p > 0`, the residue translation agrees with
ordinary subtraction. -/
theorem residueDiff_eq {n k p : ℕ} (hn : k ≤ n) (hp : 0 < p) :
    residueDiff k p n = cutSum p n - cutSum p (n - k) := by
  unfold residueDiff
  congr 1
  apply cut_congr
  have he : n + k * (p ^ 3 - 1) = n - k + k * p ^ 3 := by
    rw [Nat.mul_sub, mul_one]
    have hh := Nat.le_mul_of_pos_right k (by positivity : 0 < p ^ 3)
    omega
  rw [he]
  exact Nat.add_mul_mod_self_right _ _ _

private lemma cut_range (p n : ℕ) : 0 ≤ cutSum p n ∧ cutSum p n ≤ 3 := by
  refine ⟨sum_nonneg fun _ _ => Int.fract_nonneg _, ?_⟩
  refine le_trans (sum_le_sum (s := Ico 1 4)
    (fun i _ => (Int.fract_lt_one (n / (p : ℝ) ^ i)).le)) ?_
  norm_num [Nat.card_Ico]

private lemma diff_le (k p n : ℕ) : |residueDiff k p n| ≤ 3 := by
  unfold residueDiff
  rw [abs_le]
  constructor <;> linarith [cut_range p n, cut_range p (n + k * (p ^ 3 - 1))]

private lemma boundary (f : ℕ → ℝ) (h : ∀ n, |f n| ≤ 3 ^ 16) (N u : ℕ) :
    ∑ n ∈ range N, (f n - f (n + u)) ≤ 2 * u * (3 : ℝ) ^ 16 := by
  have he := sum_range_add f N u
  rw [add_comm N u, sum_range_add] at he
  have h₁ : ∑ n ∈ range u, f n ≤ u * (3 : ℝ) ^ 16 := by
    simpa using sum_le_sum (s := range u) fun n _ => (le_abs_self _).trans (h n)
  have h₂ : -(∑ n ∈ range u, f (N + n)) ≤ u * (3 : ℝ) ^ 16 := by
    rw [← sum_neg_distrib]
    simpa using sum_le_sum (s := range u) fun n _ => (neg_le_abs _).trans (h (N + n))
  simp_rw [sum_sub_distrib, add_comm _ u]
  linarith

private lemma singleton_bound (P k N : ℕ) (p : Fin 16 → ℕ)
    (hp : ∀ i, (p i).Prime) (hp' : ∀ i, p i ≤ 2 * P)
    (i : Fin 16) (hi : ∀ j, j ≠ i → p j ≠ p i) :
    ∑ n ∈ range N, ∏ j, residueDiff k (p j) n ≤
      2 * (2 * (P : ℝ)) ^ 48 * 3 ^ 16 := by
  let T := univ.erase i
  let M := ∏ j ∈ T, p j ^ 3
  have hM : 0 < M := prod_pos fun j _ => pow_pos (hp j).pos 3
  have hco : (p i ^ 3).Coprime M := Nat.Coprime.prod_right fun j hj =>
    ((Nat.coprime_primes (hp i) (hp j)).mpr (hi j (mem_erase.mp hj).1).symm).pow 3 3
  let v := k * (p i ^ 3 - 1)
  let u := Nat.chineseRemainder hco v 0
  have hu : (u : ℕ) ≤ (2 * P) ^ 48 := by
    have hh := Nat.chineseRemainder_lt_mul hco v 0 (pow_ne_zero _ (hp i).ne_zero) hM.ne'
    refine hh.le.trans ?_
    unfold M T
    rw [mul_prod_erase _ (fun j => p j ^ 3) (mem_univ i)]
    refine (prod_le_prod (fun j _ => Nat.pow_le_pow_left (hp' j) 3)).trans ?_
    rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  let g (n : ℕ) := ∏ j ∈ T, residueDiff k (p j) n
  let f (n : ℕ) := cutSum (p i) n * g n
  have hf (n : ℕ) : |f n| ≤ 3 ^ 16 := by
    rw [show f n = _ * g n from rfl, abs_mul]
    have ht : |g n| ≤ 3 ^ 15 := by
      unfold g
      rw [abs_prod]
      refine (prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => diff_le k (p j) n)).trans ?_
      norm_num [T, card_erase_of_mem]
    rw [pow_succ' (3 : ℝ) 15]
    exact mul_le_mul (by rw [abs_of_nonneg (cut_range _ _).1]; exact (cut_range _ _).2)
      ht (abs_nonneg _) (by norm_num)
  have hg (n : ℕ) : g (n + u) = g n := by
    refine prod_congr rfl fun j hj => ?_
    have h : (u : ℕ) ≡ 0 [MOD p j ^ 3] :=
      u.property.2.of_dvd (dvd_prod_of_mem (fun j => p j ^ 3) hj)
    have he := h.add_left n
    rw [add_zero] at he
    exact congrArg₂ (· - ·) (cut_congr he) (cut_congr (he.add_right _))
  have he (n : ℕ) : ∏ j, residueDiff k (p j) n = f n - f (n + u) := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    change (cutSum (p i) n - cutSum (p i) (n + v)) * g n = _
    unfold f
    rw [hg, cut_congr (u.property.1.add_left n), sub_mul]
  simp_rw [he]
  refine (boundary f hf N u).trans ?_
  gcongr
  exact_mod_cast hu

/-- For a fixed column `k` and doubling interval of primes `(P,2P]`, sum
the sixteenth powers of the total residue differences over `0 ≤ n < N`.
The first term bounds the endpoint errors from singleton primes and the
second bounds tuples using at most eight primes. -/
theorem residue_moment (k P N : ℕ) :
    ∑ n ∈ range N, (∑ p ∈ primeBlock P, residueDiff k p n) ^ 16 ≤
      ((primeBlock P).card : ℝ) ^ 16 * (2 * (2 * (P : ℝ)) ^ 48 * 3 ^ 16) +
        (((primeBlock P).card : ℝ) ^ 8 * (2 ^ 8 * 8 ^ 16)) * (N * (3 : ℝ) ^ 16) := by
  have hs (f : Fin 16 → ↥(primeBlock P)) (i : Fin 16) (hi : ∀ j, j ≠ i → f j ≠ f i) :=
    singleton_bound P k N (fun j => (f j).val) (fun j => (mem_filter.mp (f j).property).2)
      (fun j => (mem_Ioc.mp (mem_filter.mp (f j).property).1).2) i
      (fun j hj h => hi j hj (Subtype.ext h))
  have h := tuple_moment (fun p : ↥(primeBlock P) => residueDiff k p.val) N (by positivity)
    (fun p n => diff_le k p.val n) hs
  rw [Fintype.card_coe] at h
  refine le_trans (le_of_eq (sum_congr rfl fun n _ => ?_)) h
  exact congrArg (fun t : ℝ => t ^ 16) (sum_attach (primeBlock P) (fun p => residueDiff k p n)).symm

end MathlibExt.NumberTheory.SquarefreeBinomial
