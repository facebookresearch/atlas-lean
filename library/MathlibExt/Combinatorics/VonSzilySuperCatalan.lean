/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

section
namespace MetaMathlibExt


/-- If-form binomial: genuinely 0 for negative index (unlike toNat form). -/
private def wzB (N : ℕ) (t : ℤ) : ℚ := if 0 ≤ t then ((Nat.choose N t.toNat : ℕ) : ℚ) else 0

private def wzE (M N : ℕ) (k : ℤ) : ℚ :=
  (-1 : ℚ) ^ k * wzB (2 * M) ((M : ℤ) + k) * wzB (2 * N) ((N : ℤ) + k)

private def wzElow (M N : ℕ) (k : ℤ) : ℚ :=
  (-1 : ℚ) ^ k * wzB (2 * M - 2) (((M : ℤ) - 1) + k) * wzB (2 * N) ((N : ℤ) + k)

private def wzG (M N : ℕ) (j : ℤ) : ℚ :=
  (-1 : ℚ) ^ (j + 1) * wzB (2 * M - 1) ((M : ℤ) - j) * (2 * (N : ℚ)) *
    wzB (2 * N - 1) ((N : ℤ) - j)

private lemma wzB_of_nonneg (N : ℕ) (t : ℤ) (h : 0 ≤ t) :
    wzB N t = ((Nat.choose N t.toNat : ℕ) : ℚ) := by
  unfold wzB
  simp [h]

private lemma wzB_neg (N : ℕ) (t : ℤ) (h : t < 0) : wzB N t = 0 := by
  have h' : ¬ (0 : ℤ) ≤ t := by omega
  unfold wzB
  simp [h']

private lemma wzB_gt (N : ℕ) (t : ℤ) (h : (N : ℤ) < t) : wzB N t = 0 := by
  unfold wzB
  split_ifs with h0
  · have hlt : N < t.toNat := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  · rfl

/-- Telescoping sum over an integer interval. -/
private lemma wz_sum_Icc_sub (G : ℤ → ℚ) (a b : ℤ) (hab : a ≤ b + 1) :
    ∑ k ∈ Finset.Icc a b, (G (k + 1) - G k) = G (b + 1) - G a := by
  have key : ∀ n : ℤ, a - 1 ≤ n →
      ∑ k ∈ Finset.Icc a n, (G (k + 1) - G k) = G (n + 1) - G a := by
    intro n hn
    induction n, hn using Int.leInduction with
    | base =>
      have he : Finset.Icc a (a - 1) = (∅ : Finset ℤ) := by
        apply Finset.Icc_eq_empty
        omega
      rw [he, Finset.sum_empty]
      rw [sub_add_cancel, sub_self]
    | succ n hnm ih =>
      have hmem : n + 1 ∉ Finset.Icc a n := by
        simp only [Finset.mem_Icc]
        omega
      have hins : Finset.Icc a (n + 1) = insert (n + 1) (Finset.Icc a n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hins, Finset.sum_insert hmem, ih]
      ring
  exact key b (by omega)

/-- At an integer index `t` equal to the cast of a natural number `s`, the if-form
binomial is the ordinary binomial: `wzB N t = C(N, s)`. -/
private lemma wzB_eq_choose (N s : ℕ) {t : ℤ} (h : t = (s : ℤ)) :
    wzB N t = ((Nat.choose N s : ℕ) : ℚ) := by
  subst h
  rw [wzB_of_nonneg _ _ (by positivity), Int.toNat_natCast]

/-- If-form summatory function. -/
private def wzF (m n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc (max (-(m : ℤ)) (-(n : ℤ))) (min ((m : ℤ)) ((n : ℤ))), wzE m n k

/-- The low sum at level M equals F at level M-1. -/
private lemma wz_flow_eq (M N : ℕ) (hM : 1 ≤ M) :
    wzF (M - 1) N
      = ∑ k ∈ Finset.Icc (max (-((M : ℤ) - 1)) (-(N : ℤ)))
          (min (((M : ℤ) - 1)) ((N : ℤ))), wzElow M N k := by
  have hcast : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  have h2M : 2 * (M - 1) = 2 * M - 2 := by omega
  have term_eq : ∀ k : ℤ, wzE (M - 1) N k = wzElow M N k := by
    intro k
    simp only [wzE, wzElow, h2M, hcast]
  have rlo : max (-((M - 1 : ℕ) : ℤ)) (-(N : ℤ))
      = max (-((M : ℤ) - 1)) (-(N : ℤ)) := by rw [hcast]
  have rhi : min (((M - 1 : ℕ) : ℤ)) ((N : ℤ))
      = min (((M : ℤ) - 1)) ((N : ℤ)) := by rw [hcast]
  unfold wzF
  rw [rlo, rhi]
  exact Finset.sum_congr rfl (fun k _ => term_eq k)

/-- The low sum extends from S' to S (extra points vanish in if-form). -/
private lemma wz_extend (M N : ℕ) (hM : 1 ≤ M) :
    (∑ k ∈ Finset.Icc (max (-((M : ℤ) - 1)) (-(N : ℤ)))
        (min (((M : ℤ) - 1)) ((N : ℤ))), wzElow M N k)
    = ∑ k ∈ Finset.Icc (max (-(M : ℤ)) (-(N : ℤ)))
        (min ((M : ℤ)) ((N : ℤ))), wzElow M N k := by
  by_cases hMN : M ≤ N
  · -- M ≤ N: S' = Icc(-(M-1), M-1), S = Icc(-M, M); add two vanishing points.
    have hlo : max (-((M : ℤ) - 1)) (-(N : ℤ)) = -((M : ℤ) - 1) := by
      apply max_eq_left
      omega
    have hhi : min (((M : ℤ) - 1)) ((N : ℤ)) = ((M : ℤ) - 1) := by
      apply min_eq_left
      omega
    have hSlo : max (-(M : ℤ)) (-(N : ℤ)) = -(M : ℤ) := by
      apply max_eq_left
      omega
    have hShi : min ((M : ℤ)) ((N : ℤ)) = (M : ℤ) := by
      apply min_eq_left
      omega
    rw [hlo, hhi, hSlo, hShi]
    have low0 : wzElow M N (-(M : ℤ)) = 0 := by
      unfold wzElow
      rw [show wzB (2 * M - 2) (((M : ℤ) - 1) + (-(M : ℤ))) = 0 from
        wzB_neg _ _ (by omega)]
      simp
    have high0 : wzElow M N ((M : ℤ)) = 0 := by
      unfold wzElow
      rw [show wzB (2 * M - 2) (((M : ℤ) - 1) + (M : ℤ)) = 0 from
        wzB_gt _ _ (by omega)]
      simp
    have hSS : Finset.Icc (-(M : ℤ)) ((M : ℤ))
        = insert (-(M : ℤ)) (insert ((M : ℤ))
          (Finset.Icc (-((M : ℤ) - 1)) (((M : ℤ) - 1)))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem1 : -(M : ℤ)
        ∉ insert ((M : ℤ)) (Finset.Icc (-((M : ℤ) - 1)) (((M : ℤ) - 1))) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hmem2 : (M : ℤ) ∉ Finset.Icc (-((M : ℤ) - 1)) (((M : ℤ) - 1)) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hSS, Finset.sum_insert hmem1, Finset.sum_insert hmem2, low0, high0]
    simp
  · have hNM : N < M := by omega
    -- N < M: the ranges coincide.
    have hlo : max (-((M : ℤ) - 1)) (-(N : ℤ)) = max (-(M : ℤ)) (-(N : ℤ)) := by
      have e1 : max (-((M : ℤ) - 1)) (-(N : ℤ)) = -(N : ℤ) := by
        apply max_eq_right
        omega
      have e2 : max (-(M : ℤ)) (-(N : ℤ)) = -(N : ℤ) := by
        apply max_eq_right
        omega
      rw [e1, e2]
    have hhi : min (((M : ℤ) - 1)) ((N : ℤ)) = min ((M : ℤ)) ((N : ℤ)) := by
      have e1 : min (((M : ℤ) - 1)) ((N : ℤ)) = (N : ℤ) := by
        apply min_eq_right
        omega
      have e2 : min ((M : ℤ)) ((N : ℤ)) = (N : ℤ) := by
        apply min_eq_right
        omega
      rw [e1, e2]
    rw [hlo, hhi]

/-- Lower the top index using complementary indices `r + s = n`. The factors of `n`
keep both identities valid even when `n = 0`. -/
private lemma wzB_step (n : ℕ) (r s : ℤ) (h : r + s = n) :
    (n : ℚ) * wzB (n - 1) r = s * wzB n s ∧
    (n : ℚ) * wzB (n - 1) (r - 1) = r * wzB n s := by
  by_cases hr : r < 0
  · rw [wzB_neg _ _ hr, wzB_neg _ (r - 1) (by omega), wzB_gt n s (by omega)]
    simp
  by_cases hs : s < 0
  · rw [wzB_neg _ _ hs, wzB_gt (n - 1) r (by omega)]
    by_cases hn : n = 0
    · simp [hn]
    rw [wzB_gt (n - 1) (r - 1) (by omega)]
    simp
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, r = a := ⟨r.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, s = b := ⟨s.toNat, by omega⟩
  cases n with
  | zero => simp [show a = 0 by omega, show b = 0 by omega]
  | succ n =>
    rw [Nat.succ_sub_one, wzB_eq_choose n a rfl, wzB_eq_choose (n + 1) b rfl,
      Nat.choose_symm_of_eq_add (show n + 1 = b + a by omega)]
    constructor
    · have hchoose := Nat.choose_mul_succ_eq n a
      rw [show n + 1 - a = b by omega] at hchoose
      rw [mul_comm, mul_comm ((b : ℤ) : ℚ)]
      exact_mod_cast hchoose
    · cases a with
      | zero => rw [wzB_neg _ _ (by omega)]; simp
      | succ a =>
        rw [wzB_eq_choose n a (by omega), mul_comm _ (↑((n + 1).choose (a + 1)) : ℚ)]
        exact_mod_cast Nat.add_one_mul_choose_eq n a

/-- The same WZ identity holds at every integer index, including the endpoints. -/
private lemma wz_pointwise (M N : ℕ) (hM : 1 ≤ M) (k : ℤ) :
    ((M : ℚ) + (N : ℚ)) * wzE M N k
      - 2 * (2 * (M : ℚ) - 1) * wzElow M N k
      = wzG M N (k + 1) - wzG M N k := by
  have step (m : ℕ) := wzB_step (2 * m) (m - k) (m + k) (by omega)
  have hlow := (wzB_step (2 * M - 1) (M - 1 + k) (M - k) (by omega)).1
  rw [show 2 * M - 1 - 1 = 2 * M - 2 by omega, Nat.cast_sub (by omega : 1 ≤ 2 * M)] at hlow
  obtain ⟨hm, hm'⟩ := step M
  obtain ⟨hn, hn'⟩ := step N
  push_cast at hm hm' hn hn' hlow
  have hprev := congrArg₂ (· * ·) hm hn
  have hnext := congrArg₂ (· * ·) hm' hn'
  have hscale : (2 * (M : ℚ)) * ((2 * M - 1) * wzB (2 * M - 2) (M - 1 + k)) =
      (M - (k : ℚ)) * ((M + (k : ℚ)) * wzB (2 * M) (M + k)) := by
    rw [hlow, mul_left_comm, hm]
  -- Clear only the factor `2M`; no positivity assumption on `N` is needed.
  apply mul_left_cancel₀ (show 2 * (M : ℚ) ≠ 0 by positivity)
  unfold wzE wzElow wzG
  rw [sub_add_eq_sub_sub, sub_add_eq_sub_sub, zpow_add_one₀ (by norm_num : (-1 : ℚ) ≠ 0) (k + 1),
    zpow_add_one₀ (by norm_num : (-1 : ℚ) ≠ 0) k]
  linear_combination -2 * (-1 : ℚ) ^ k * wzB (2 * N) (N + k) * hscale -
    (-1 : ℚ) ^ k * hprev - (-1 : ℚ) ^ k * hnext

/-- The WZ recurrence for the if-form sums. -/
private lemma wz_recurrence (M N : ℕ) (hM : 1 ≤ M) :
    ((M : ℚ) + (N : ℚ)) * wzF M N - 2 * (2 * (M : ℚ) - 1) * wzF (M - 1) N = 0 := by
  rw [wz_flow_eq M N hM, wz_extend M N hM]
  have hab : max (-(M : ℤ)) (-(N : ℤ)) ≤ min ((M : ℤ)) ((N : ℤ)) + 1 := by
    omega
  have hGtop : wzG M N (min ((M : ℤ)) ((N : ℤ)) + 1) = 0 := by
    by_cases hMN : M ≤ N
    · have e : min ((M : ℤ)) ((N : ℤ)) = (M : ℤ) := by
        apply min_eq_left
        omega
      rw [e]
      unfold wzG
      rw [show wzB (2 * M - 1) ((M : ℤ) - ((M : ℤ) + 1)) = 0 from
        wzB_neg _ _ (by omega)]
      simp
    · have e : min ((M : ℤ)) ((N : ℤ)) = (N : ℤ) := by
        apply min_eq_right
        omega
      rw [e]
      unfold wzG
      rw [show wzB (2 * N - 1) ((N : ℤ) - ((N : ℤ) + 1)) = 0 from
        wzB_neg _ _ (by omega)]
      simp
  have hGbot : wzG M N (max (-(M : ℤ)) (-(N : ℤ))) = 0 := by
    by_cases hMN : M ≤ N
    · have e : max (-(M : ℤ)) (-(N : ℤ)) = -(M : ℤ) := by
        apply max_eq_left
        omega
      rw [e]
      unfold wzG
      rw [show wzB (2 * M - 1) ((M : ℤ) - (-(M : ℤ))) = 0 from
        wzB_gt _ _ (by omega)]
      simp
    · by_cases hN0 : N = 0
      · subst hN0
        unfold wzG
        simp
      · have hN : 1 ≤ N := by omega
        have e : max (-(M : ℤ)) (-(N : ℤ)) = -(N : ℤ) := by
          apply max_eq_right
          omega
        rw [e]
        unfold wzG
        rw [show wzB (2 * N - 1) ((N : ℤ) - (-(N : ℤ))) = 0 from
          wzB_gt _ _ (by omega)]
        simp
  simp only [wzF]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl (fun k _ => wz_pointwise M N hM k),
    wz_sum_Icc_sub _ _ _ hab, hGtop, hGbot, sub_self]

/-- Sign bridge: natAbs-pow in ℤ equals zpow. -/
private lemma wz_sign (k : ℤ) : (((-1 : ℤ) ^ k.natAbs : ℤ) : ℚ) = (-1 : ℚ) ^ k := by
  rcases Int.even_or_odd k with he | ho
  · have heN : Even k.natAbs := he.natAbs
    rw [heN.neg_one_pow, he.neg_one_zpow]
    simp
  · have hoN : Odd k.natAbs := ho.natAbs
    rw [hoN.neg_one_pow, ho.neg_one_zpow]
    simp

/-- The if-form sum equals the target's sum cast to ℚ. -/
private lemma wz_bridge (m n : ℕ) : wzF m n
    = (((∑ k ∈ Finset.Icc (max (-(m : ℤ)) (-(n : ℤ))) (min ((m : ℤ)) ((n : ℤ))),
      (-1 : ℤ) ^ k.natAbs * (Nat.choose (2 * m) (Int.toNat ((m : ℤ) + k)) : ℤ) *
        (Nat.choose (2 * n) (Int.toNat ((n : ℤ) + k)) : ℤ)) : ℤ) : ℚ) := by
  unfold wzF
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_Icc] at hk
  unfold wzE
  rw [wzB_of_nonneg _ _ (by omega), wzB_of_nonneg _ _ (by omega)]
  simp only [Int.cast_mul, Int.cast_natCast]
  rw [wz_sign k]

/-- Base case of the key equation. -/
private lemma wz_base (N : ℕ) :
    wzF 0 N * (((Nat.factorial 0 : ℕ) : ℚ) * ((Nat.factorial N : ℕ) : ℚ) *
      ((Nat.factorial (0 + N) : ℕ) : ℚ))
    = ((Nat.factorial (2 * 0) : ℕ) : ℚ) * ((Nat.factorial (2 * N) : ℕ) : ℚ) := by
  have hF0 : wzF 0 N = ((Nat.choose (2 * N) N : ℕ) : ℚ) := by
    have hlo : max (-((0 : ℕ) : ℤ)) (-(N : ℤ)) = 0 := by omega
    have hhi : min (((0 : ℕ) : ℤ)) ((N : ℤ)) = 0 := by omega
    unfold wzF
    rw [hlo, hhi, Finset.Icc_self, Finset.sum_singleton]
    have b1 : wzB (2 * 0) (((0 : ℕ) : ℤ) + (0 : ℤ))
        = ((Nat.choose (2 * 0) 0 : ℕ) : ℚ) :=
      wzB_eq_choose (2 * 0) 0 (by simp)
    have b2 : wzB (2 * N) (((N : ℕ) : ℤ) + (0 : ℤ))
        = ((Nat.choose (2 * N) N : ℕ) : ℚ) :=
      wzB_eq_choose (2 * N) N (by simp)
    unfold wzE
    rw [b1, b2]
    simp
  have hC : (Nat.choose (2 * N) N) * (Nat.factorial N) * (Nat.factorial N)
      = Nat.factorial (2 * N) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show N ≤ 2 * N by omega)
    have e : 2 * N - N = N := by omega
    rw [e] at h
    exact h
  have hCq : ((Nat.choose (2 * N) N : ℕ) : ℚ)
      * (((Nat.factorial N : ℕ) : ℚ) * ((Nat.factorial N : ℕ) : ℚ))
      = ((Nat.factorial (2 * N) : ℕ) : ℚ) := by
    rw [← mul_assoc]
    exact_mod_cast hC
  simp only [Nat.factorial_zero, Nat.zero_add, mul_zero, Nat.cast_one, one_mul]
  rw [hF0]
  linear_combination hCq

/-- Key equation by induction on m. -/
private lemma wz_key (m n : ℕ) :
    wzF m n * (((Nat.factorial m : ℕ) : ℚ) * ((Nat.factorial n : ℕ) : ℚ) *
      ((Nat.factorial (m + n) : ℕ) : ℚ))
    = ((Nat.factorial (2 * m) : ℕ) : ℚ) * ((Nat.factorial (2 * n) : ℕ) : ℚ) := by
  induction m with
  | zero => exact wz_base n
  | succ m ih =>
    have hM : 1 ≤ m + 1 := by omega
    have hrec := wz_recurrence (m + 1) n hM
    rw [Nat.add_sub_cancel] at hrec
    have r1 : ((Nat.factorial (m + 1) : ℕ) : ℚ)
        = ((m + 1 : ℕ) : ℚ) * ((Nat.factorial m : ℕ) : ℚ) := by
      have h : Nat.factorial (m + 1) = (m + 1) * Nat.factorial m :=
        Nat.factorial_succ m
      rw [h, Nat.cast_mul]
    have r2 : ((Nat.factorial ((m + 1) + n) : ℕ) : ℚ)
        = (((m + 1 : ℕ) : ℚ) + ((n : ℕ) : ℚ)) * ((Nat.factorial (m + n) : ℕ) : ℚ) := by
      have h : (m + 1) + n = (m + n) + 1 := by omega
      have hf : Nat.factorial ((m + 1) + n) = ((m + 1) + n) * Nat.factorial (m + n) := by
        conv_lhs => rw [h]
        rw [Nat.factorial_succ, ← h]
      rw [hf, Nat.cast_mul]
      have hc : ((((m + 1) + n : ℕ)) : ℚ) = ((m + 1 : ℕ) : ℚ) + ((n : ℕ) : ℚ) := by
        push_cast
        ring
      rw [hc]
    have f1 : Nat.factorial (2 * (m + 1)) = (2 * (m + 1)) * Nat.factorial (2 * (m + 1) - 1) := by
      have e : 2 * (m + 1) = (2 * (m + 1) - 1) + 1 := by omega
      rw [e, Nat.factorial_succ, ← e]
    have f2 : Nat.factorial (2 * (m + 1) - 1)
        = (2 * (m + 1) - 1) * Nat.factorial (2 * m) := by
      have e : 2 * (m + 1) - 1 = (2 * m) + 1 := by omega
      rw [e, Nat.factorial_succ]
    have r3 : ((Nat.factorial (2 * (m + 1)) : ℕ) : ℚ)
        = (2 * ((m + 1 : ℕ) : ℚ)) * ((2 * ((m + 1 : ℕ) : ℚ)) - 1) *
          ((Nat.factorial (2 * m) : ℕ) : ℚ) := by
      rw [f1, f2]
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      have c2 : (((2 * (m + 1) - 1 : ℕ)) : ℚ) = 2 * ((m + 1 : ℕ) : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * (m + 1))]
        push_cast
        ring
      rw [c2]
      ring
    rw [r1, r2, r3]
    linear_combination (((m + 1 : ℕ) : ℚ) *
        (((Nat.factorial m : ℕ) : ℚ) * ((Nat.factorial n : ℕ) : ℚ) *
          ((Nat.factorial (m + n) : ℕ) : ℚ))) * hrec +
        (((m + 1 : ℕ) : ℚ) * (2 * (2 * ((m + 1 : ℕ) : ℚ) - 1))) * ih

/-- **Von Szily's identity for super Catalan numbers.** For all natural numbers $m$ and $n$,
$$
\left\lfloor \frac{(2m)!\,(2n)!}{m!\,n!\,(m+n)!} \right\rfloor
= \sum_{k=\max(-m,-n)}^{\min(m,n)} (-1)^k \binom{2m}{m+k} \binom{2n}{n+k},
$$
where the sum runs over the integers $k$ with $\max(-m, -n) \le k \le \min(m, n)$.

The quotient inside the floor is the super Catalan number $S(m, n)$. The source sums over all
$k \in \mathbb{Z}$; only the terms in this range are nonzero.

Proves `Wanted` entry `von_szily_super_catalan_identity`.

Source: Kendra Killpatrick, *Super FiboCatalan Numbers and Their Lucas
Analogues*, Journal of Integer Sequences 28 (2025), Article 25.5.8, von
Szily identity quoted in the Open problems section, lines 671–674,
<https://cs.uwaterloo.ca/journals/JIS/VOL28/Killpatrick/killp6.tex>,
citing I. Gessel, *Super ballot numbers*, J. Symbolic Comput. 14 (1992),
p. 11.
-/
theorem von_szily_super_catalan_identity (m n : ℕ) :
    (((2 * m).factorial * (2 * n).factorial /
        (m.factorial * n.factorial * (m + n).factorial) : ℕ) : ℤ) =
      ∑ k ∈ Finset.Icc (max (-(m : ℤ)) (-(n : ℤ))) (min (m : ℤ) (n : ℤ)),
        (-1 : ℤ) ^ k.natAbs *
          (Nat.choose (2 * m) (Int.toNat ((m : ℤ) + k)) : ℤ) *
          (Nat.choose (2 * n) (Int.toNat ((n : ℤ) + k)) : ℤ) := by
  have key := wz_key m n
  have br := wz_bridge m n
  have hq : ((((∑ k ∈ Finset.Icc (max (-(m : ℤ)) (-(n : ℤ))) (min ((m : ℤ)) ((n : ℤ))),
      (-1 : ℤ) ^ k.natAbs * (Nat.choose (2 * m) (Int.toNat ((m : ℤ) + k)) : ℤ) *
        (Nat.choose (2 * n) (Int.toNat ((n : ℤ) + k)) : ℤ)) : ℤ)) : ℚ) *
      (((Nat.factorial m : ℕ) : ℚ) * ((Nat.factorial n : ℕ) : ℚ) *
        ((Nat.factorial (m + n) : ℕ) : ℚ))
      = ((Nat.factorial (2 * m) : ℕ) : ℚ) * ((Nat.factorial (2 * n) : ℕ) : ℚ) := by
    rw [← br]
    exact key
  have hz : (∑ k ∈ Finset.Icc (max (-(m : ℤ)) (-(n : ℤ))) (min ((m : ℤ)) ((n : ℤ))),
      (-1 : ℤ) ^ k.natAbs * (Nat.choose (2 * m) (Int.toNat ((m : ℤ) + k)) : ℤ) *
        (Nat.choose (2 * n) (Int.toNat ((n : ℤ) + k)) : ℤ)) *
      (((m.factorial : ℕ) : ℤ) * ((n.factorial : ℕ) : ℤ) *
        (((m + n).factorial : ℕ) : ℤ))
      = (((2 * m).factorial : ℕ) : ℤ) * (((2 * n).factorial : ℕ) : ℤ) := by
    exact_mod_cast hq
  have hdvd : (Nat.factorial m * Nat.factorial n * Nat.factorial (m + n)) ∣
      (Nat.factorial (2 * m) * Nat.factorial (2 * n)) := by
    have hz' : (((Nat.factorial (2 * m) * Nat.factorial (2 * n) : ℕ)) : ℤ)
        = (((Nat.factorial m * Nat.factorial n * Nat.factorial (m + n) : ℕ)) : ℤ) *
          (∑ k ∈ Finset.Icc (max (-(m : ℤ)) (-(n : ℤ))) (min ((m : ℤ)) ((n : ℤ))),
          (-1 : ℤ) ^ k.natAbs * (Nat.choose (2 * m) (Int.toNat ((m : ℤ) + k)) : ℤ) *
            (Nat.choose (2 * n) (Int.toNat ((n : ℤ) + k)) : ℤ)) := by
      simp only [Nat.cast_mul]
      linear_combination -hz
    exact Int.natCast_dvd_natCast.mp ⟨_, hz'⟩
  have hdiv : ((((2 * m).factorial * (2 * n).factorial /
        (m.factorial * n.factorial * (m + n).factorial) : ℕ) : ℤ) : ℚ) =
      ((∑ k ∈ Finset.Icc (max (-(m : ℤ)) (-(n : ℤ))) (min ((m : ℤ)) ((n : ℤ))),
          (-1 : ℤ) ^ k.natAbs * (Nat.choose (2 * m) (Int.toNat ((m : ℤ) + k)) : ℤ) *
            (Nat.choose (2 * n) (Int.toNat ((n : ℤ) + k)) : ℤ) : ℤ) : ℚ) := by
    have hpos0 : ((((Nat.factorial m * Nat.factorial n * Nat.factorial (m + n) : ℕ)) : ℚ)) ≠ 0 := by
      simp only [Nat.cast_mul]
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + n))
    rw [Int.cast_natCast, Nat.cast_div hdvd hpos0]
    simp only [Nat.cast_mul]
    have hpos : (((Nat.factorial m : ℕ)) : ℚ) * (((Nat.factorial n : ℕ)) : ℚ) *
        (((Nat.factorial (m + n) : ℕ)) : ℚ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + n))
    rw [div_eq_iff hpos]
    linear_combination -hq
  exact_mod_cast hdiv

end MetaMathlibExt
