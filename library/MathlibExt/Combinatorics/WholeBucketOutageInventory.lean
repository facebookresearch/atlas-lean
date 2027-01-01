/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Inventory recovery after whole-bucket outages

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing, p. 67. Vadhan stores keys by bucket. The independent bucket-outage model
and its inversion from total counts are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.WholeBucketOutageInventory
open Polynomial

/-- **Generating polynomial for the total served by independently gated buckets.** A
list entry $k$ encodes a nonempty bucket of size $k+1$. Its gate is open with common
probability $p$. A coefficient records the probability of serving exactly that total
number of keys, with all keys in an open bucket served and none in a closed one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing, p. 67. Vadhan considers keys stored in a directory. The whole-bucket
outage experiment is defined here. -/
noncomputable def served (p : ℝ) : List ℕ → ℝ[X]
  | [] => 1
  | k::L => (C (1-p)+C p*X^(k+1))*served p L

/-- **The total-count law determines repeated positive loads and the opening bias.**
For each of two nonempty directories, list its loads in nondecreasing order, encoding
one less than each load. At an unknown common opening chance strictly between zero
and one, the served-count distribution agrees with a competing interior model exactly
when the rate and the full lists agree. Empty buckets are not represented and cannot
be inferred. No restriction on repeated loads or on their common divisors is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing, p. 67. Vadhan describes bucket storage. The unknown-rate and
repeated-load identification from the total served count is proved here. -/
theorem identify (L M : List ℕ) (p q : ℝ) (pl : p ∈ Set.Ioo 0 1) (pq : q ∈ Set.Ioo 0 1)
    (ord : L.Pairwise (· ≤ ·)) (sort : M.Pairwise (· ≤ ·)) (nonempty : L ≠ []) :
    served p L=served q M ↔ p=q ∧ L=M := by
  have ends (s : ℝ) (hs : s ∈ Set.Ioo 0 1) (V : List ℕ) :
      (served s V).coeff 0=(1-s)^V.length ∧ (served s V).leadingCoeff=s^V.length := by
    induction V with
    | nil => simp [served]
    | cons k V ih =>
      have deg : (C (1-s) : ℝ[X]).degree < (C s*X^(k+1)).degree := by
        rw [degree_C_mul hs.1.ne',degree_X_pow,degree_C (sub_pos.mpr hs.2).ne']
        exact_mod_cast Nat.zero_lt_succ k
      constructor
      · have h := ih.1; rw [coeff_zero_eq_eval_zero] at h
        rw [served,coeff_zero_eq_eval_zero,eval_mul,eval_add,eval_mul,eval_C,eval_C,eval_pow,eval_X,
          zero_pow (Nat.succ_ne_zero _),mul_zero,add_zero,h,List.length_cons,pow_succ,mul_comm]
      · rw [served,leadingCoeff_mul,leadingCoeff_add_of_degree_lt deg,leadingCoeff_mul,
          leadingCoeff_C,leadingCoeff_X_pow,mul_one,ih.2,List.length_cons,pow_succ,mul_comm]
  constructor
  · intro eq; have e₀ := congrArg (fun H : ℝ[X] ↦ H.coeff 0) eq
    have e₁ := congrArg leadingCoeff eq
    rw [(ends p pl L).1,(ends q pq M).1] at e₀; rw [(ends p pl L).2,(ends q pq M).2] at e₁
    have size (a b : ℝ) (u v : ℕ) (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1)
        (sm : u<v) (lo : (1-a)^u=(1-b)^v) (hi : a^u=b^v) : False := by
      have ord : a < b := by
        by_contra! h; have ord := pow_le_pow_left₀ hb.1.le h u
        rw [hi] at ord; exact (pow_right_strictAnti₀ hb.1 hb.2 sm).not_ge ord
      have x := pow_le_pow_left₀ (sub_pos.mpr hb.2).le (by linarith : 1-b≤1-a) u
      have y := pow_right_strictAnti₀ (sub_pos.mpr hb.2) (by linarith [hb.1]) sm
      linarith
    have sz : L.length=M.length := by
      rcases lt_trichotomy L.length M.length with h|h|h
      · exact (size p q _ _ pl pq h e₀ e₁).elim
      · exact h
      · exact (size q p _ _ pq pl h e₀.symm e₁.symm).elim
    have rate := (pow_left_inj₀ pl.1.le pq.1.le (List.length_pos_iff.mpr nonempty).ne').mp
      (sz ▸ e₁ : p^L.length=q^L.length)
    subst q; clear e₀ e₁ sz nonempty; refine ⟨rfl,?_⟩
    let base := fun k : ℕ ↦ (C (1-p)+C p*X^(k+1) : ℝ[X])
    have cf (k : ℕ) (V : List ℕ) (n : ℕ) : (served p (k::V)).coeff n =
        (1-p)*(served p V).coeff n+p*(if k+1≤n then (served p V).coeff (n-(k+1)) else 0) := by
      simp only [served,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul']
    have small (V : List ℕ) (n : ℕ) (pos : 0<n) (lt : ∀ k∈V,n≤k) : (served p V).coeff n=0 := by
      induction V with
      | nil => simp [served,coeff_one,show n≠0 by omega]
      | cons k V ih =>
        rw [cf,ite_eq_right (by have := lt k (by simp); omega : ¬k+1≤n),
          ih (fun i h ↦ lt i (by simp [h]))]; ring
    have nn (V : List ℕ) (n : ℕ) : 0 ≤ (served p V).coeff n := by
      induction V generalizing n with
      | nil => simp [served,coeff_one]; split_ifs <;> norm_num
      | cons k V ih =>
        rw [cf]; apply add_nonneg (mul_nonneg (sub_pos.mpr pl.2).le (ih n))
        apply mul_nonneg pl.1.le; split_ifs <;> first | apply ih | rfl
    have low (k : ℕ) (V : List ℕ) : 0 < (served p (k::V)).coeff (k+1) := by
      rw [cf,ite_eq_left le_rfl,Nat.sub_self,(ends p pl V).1]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr pl.2).le (nn V _))
        (mul_pos pl.1 (pow_pos (sub_pos.mpr pl.2) _))
    have diff k v (V W : List ℕ) (gt : k<v) (sorted : (v::W).Pairwise (·≤·)) :
        served p (k::V)≠served p (v::W) := by
      intro same; have low' := low k V; rw [same,small (v::W) (k+1) (by omega)] at low'
      · exact (lt_irrefl _ low')
      · intro i hi; rcases List.mem_cons.mp hi with rfl|hi
        · omega
        · have := (List.pairwise_cons.mp sorted).1 i hi; omega
    induction L generalizing M with
    | nil => cases M with
             | nil => rfl
             | cons v W => have h := low v W; rw [← eq] at h; simp [served,coeff_one] at h
    | cons k V ih => cases M with
      | nil => have h := low k V; rw [eq] at h; simp [served,coeff_one] at h
      | cons v W =>
        rcases lt_trichotomy k v with h|rfl|h
        · exact (diff _ _ _ _ h sort eq).elim
        · congr 1; apply ih W (List.pairwise_cons.mp ord).2 (List.pairwise_cons.mp sort).2
          apply mul_left_cancel₀ (a := base k) _ eq
          intro zero; have h := congrArg (fun H : ℝ[X] ↦ H.coeff 0) zero
          simp [base,coeff_X_pow] at h; linarith [pl.2]
        · exact (diff _ _ _ _ h ord eq.symm).elim
  · rintro ⟨rfl,rfl⟩; rfl

end MathlibExt.Combinatorics.WholeBucketOutageInventory
