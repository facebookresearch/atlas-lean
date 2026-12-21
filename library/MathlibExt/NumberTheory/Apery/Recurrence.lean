/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Adapted from the following developments:
- FormalizedPapers/NumberTheory/Apery1978/ZetaThreeIrrationality/Recurrence.lean
- FormalizedPapers/NumberTheory/Apery1978/ZetaThreeIrrationality/RecurrenceCertificate.lean
-/
module

public import MathlibExt.NumberTheory.Apery.Sequences
import all MathlibExt.NumberTheory.Apery.Internal.UCertificate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity.Finset
import all MathlibExt.NumberTheory.Apery.Sequences

/-!
# The three-term Apéry recurrence

Both sequences satisfy the same recurrence, with different initial conditions.
-/

public section

namespace Apery

open Internal


/-- For `1 ≤ n`, the three-term recurrence for the first Apéry sequence:
`(n + 1) ^ 3 * a (n + 1) - (34 * n ^ 3 + 51 * n ^ 2 + 27 * n + 5) * a n + n ^ 3 * a (n - 1) = 0`. -/
theorem a_recurrence {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1) ^ 3 * a (n + 1) - recurrenceCoeff n * a n
      + (n : ℝ) ^ 3 * a (n - 1) = 0 :=
  a_recurrence_aux hn

/-- `d`-term: `(−1)^{m+1}/(2m³C(n,m)C(n+m,m))`. -/
private noncomputable def dterm (n m : ℕ) : ℝ :=
  (-1 : ℝ) ^ (m + 1)
    / (2 * (m : ℝ) ^ 3 * (n.choose m : ℝ) * (((n + m).choose m : ℕ) : ℝ))

/-- Partial `d`-sums `s(n,k) = ∑_{1≤m≤k} d(n,m)`. -/
private noncomputable def ssum (n k : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 k, dterm n m

/-- `μ(n,k) = λ(n,k)·(cubicPartialSum(n) + s(n,k))`. -/
private noncomputable def mu (n k : ℕ) : ℝ := binomialSummand n k * (cubicPartialSum n + ssum n k)

/-- V-certificate correction term. -/
private noncomputable def Wcert (n k : ℕ) : ℝ :=
  5 * (2 * (n : ℝ) + 1) * (-(-1 : ℝ) ^ k) * (n.choose k : ℝ)
    * (((n + k).choose k : ℕ) : ℝ) * (k : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))

/-- Apéry's V-certificate. -/
private noncomputable def Vcert (n k : ℕ) : ℝ :=
  uCertificate n k * (cubicPartialSum n + ssum n k) + Wcert n k

private theorem bterm_eq_lam_mul_dterm (n k m : ℕ) :
    companionSummand n k m = binomialSummand n k * dterm n m := by
  unfold companionSummand dterm
  ring

private theorem dterm_eq_zero_of_gt {n m : ℕ} (h : n < m) : dterm n m = 0 := by
  unfold dterm
  rw [Nat.choose_eq_zero_of_lt h]
  norm_num

private theorem ssum_zero (n : ℕ) : ssum n 0 = 0 := by
  simp [ssum]

private theorem mu_zero (n : ℕ) : mu n 0 = cubicPartialSum n := by
  unfold mu
  rw [binomialSummand_zero n, ssum_zero n]
  ring

private theorem Wcert_zero (n : ℕ) : Wcert n 0 = 0 := by
  unfold Wcert
  norm_num

private theorem Wcert_eq_zero_of_gt {n k : ℕ} (h : n < k) : Wcert n k = 0 := by
  unfold Wcert
  rw [Nat.choose_eq_zero_of_lt h]
  norm_num

private theorem Vcert_top (n : ℕ) : Vcert n (n + 1) = 0 := by
  unfold Vcert
  rw [uCertificate_top n, Wcert_eq_zero_of_gt (Nat.lt_succ_self n)]
  ring

private theorem mu_eq_zero_of_gt {n k : ℕ} (h : n < k) : mu n k = 0 := by
  unfold mu
  rw [binomialSummand_eq_zero h]
  ring

/-- `d(n+1,m) = d(n,m)·(n+1−m)/(n+m+1)`. -/
private theorem dterm_up {n m : ℕ} (hm : m ≤ n) :
    dterm (n + 1) m
      = dterm n m * ((n : ℝ) + 1 - m) / ((n : ℝ) + m + 1) := by
  have e : n + 1 + m = n + m + 1 := by omega
  have hn1 : (n : ℝ) + 1 - (m : ℝ) ≠ 0 := by
    have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
    have hpos : (0 : ℝ) < (n : ℝ) + 1 - (m : ℝ) := by linarith
    exact ne_of_gt hpos
  have hnm : (n : ℝ) + (m : ℝ) + 1 ≠ 0 := by positivity
  unfold dterm
  rw [e, choose_up_div hm, choose_up_two_div]
  field_simp

/-- `d(n−1,m) = d(n,m)·(n+m)/(n−m)` for `m < n`. -/
private theorem dterm_down {n m : ℕ} (hn : 1 ≤ n) (hm : m < n) :
    dterm (n - 1) m
      = dterm n m * ((n : ℝ) + m) / ((n : ℝ) - m) := by
  have e : n - 1 + m = n + m - 1 := by omega
  have hnm : (n : ℝ) - (m : ℝ) ≠ 0 := by
    have hmn : (m : ℝ) < (n : ℝ) := by exact_mod_cast hm
    have hpos : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by linarith
    exact ne_of_gt hpos
  have hnp : (n : ℝ) + (m : ℝ) ≠ 0 := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hmR : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hpos : (0 : ℝ) < (n : ℝ) + (m : ℝ) := by linarith
    exact ne_of_gt hpos
  have hle : m ≤ n := Nat.le_of_lt hm
  unfold dterm
  rw [e, choose_down_div hn hle, choose_down_two_div hn]
  field_simp

/-- G-summand coefficients. -/
private noncomputable def gA (n k : ℕ) : ℝ :=
  (uCertificate n k - uCertificate n (k - 1)) + recurrenceCoeff n * binomialSummand n k
private noncomputable def gB (n k : ℕ) : ℝ := -((n : ℝ) + 1) ^ 3 * binomialSummand (n + 1) k
private noncomputable def gC (n k : ℕ) : ℝ := -(n : ℝ) ^ 3 * binomialSummand (n - 1) k

/-- H-side quadratic coefficients. -/
private noncomputable def hA2 (n k : ℕ) : ℝ := -gA n k + gB n k + gC n k
private noncomputable def hA1 (n k : ℕ) : ℝ :=
  -gA n k + (2 * (n : ℝ) + 1) * (gC n k - gB n k)

/-- J-numerator coefficients. -/
private noncomputable def jQ1 (n k : ℕ) : ℝ :=
  -(hA2 n k * ((n : ℝ) * ((n : ℝ) + 1)) + hA1 n k)
    / (2 * ((n : ℝ) * ((n : ℝ) + 1)) ^ 2)
private noncomputable def jQ0 (n k : ℕ) : ℝ :=
  jQ1 n k - hA1 n k / (2 * ((n : ℝ) * ((n : ℝ) + 1)))

/-- G-summand. -/
private noncomputable def Gsum (n k m : ℕ) : ℝ :=
  gA n k * dterm n m + gB n k * dterm (n + 1) m + gC n k * dterm (n - 1) m

/-- J-certificate. -/
private noncomputable def Jcert (n k m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (jQ0 n k + jQ1 n k * (m : ℝ))
    / (((n : ℝ) + m + 1) * ((n : ℝ) - m) * (n.choose m : ℝ)
      * (((n + m).choose m : ℕ) : ℝ))

/-- `α + β + γ = 0`: the uCertificate-certificate in coefficient form. -/
private theorem U_sum_zero {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    gA n k + gB n k + gC n k = 0 := by
  unfold gA gB gC
  match k with
  | 0 => omega
  | k + 1 =>
    by_cases hle : k + 1 ≤ n
    · have h := uCertificate_sub_pred hn (Nat.succ_le_succ (Nat.zero_le k)) hle
      linear_combination h
    · have e : k + 1 = n + 1 := by omega
      have e2 : n + 1 - 1 = n := by omega
      rw [e, e2]
      have h := uCertificate_sub_at_top hn
      linear_combination h

/-- The J-certificate telescopes the G-summand for `1 ≤ m < n`. -/
private theorem J_telescope {n k m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hmn : m < n)
    (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    Jcert n k m - Jcert n k (m - 1) = Gsum n k m := by
  have hsubm : (((m - 1 : ℕ)) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  have e1 : m - 1 + 1 = m := by omega
  have e2 : n + (m - 1) = n + m - 1 := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmnR : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  have hle : m ≤ n := Nat.le_of_lt hmn
  have d1 : (n : ℝ) - (m : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have d2 : (n : ℝ) + (m : ℝ) + 1 ≠ 0 := by positivity
  have d3 : (n : ℝ) + (m : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have d4 : (n : ℝ) - (m : ℝ) + 1 ≠ 0 := ne_of_gt (by linarith)
  have d5 : (m : ℝ) ≠ 0 := ne_of_gt hmR
  have d6 : (n : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
  have d7 : (n : ℝ) + ((m : ℝ) - 1) + 1 ≠ 0 := ne_of_gt (by linarith)
  have d8 : (n : ℝ) - ((m : ℝ) - 1) ≠ 0 := ne_of_gt (by linarith)
  have hC1 : (n.choose m : ℝ) ≠ 0 := by
    have hpos : 0 < n.choose m := Nat.choose_pos hle
    exact_mod_cast ne_of_gt hpos
  have hC2 : (((n + m).choose m : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < (n + m).choose m := Nat.choose_pos (Nat.le_add_left m n)
    exact_mod_cast ne_of_gt hpos
  have hγ : gC n k = -gA n k - gB n k := by
    have h := U_sum_zero hn hk hkn
    linarith
  have powm : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - 1) * (-1) := by
    have e3 : m - 1 + 1 - 1 = m - 1 := by omega
    rw [← e1, pow_succ, e3]
  have powm1 : (-1 : ℝ) ^ (m + 1) = -(-1 : ℝ) ^ m := by
    rw [pow_succ]
    ring
  unfold Jcert Gsum jQ0 jQ1 hA1 hA2
  rw [e2, hsubm, choose_kpred_div hm hle, choose_kpred_two_div hm,
    dterm_up hle, dterm_down hn hmn, hγ]
  unfold dterm
  field_simp
  rw [powm1, powm]
  ring

/-- Telescoping sum of G below `n`. -/
private theorem sum_G_Icc {n k j : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hk2 : k ≤ n + 1)
    (hj1 : 1 ≤ j) (hjn : j < n) :
    ∑ m ∈ Finset.Icc 1 j, Gsum n k m = Jcert n k j - Jcert n k 0 := by
  induction j, hj1 using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have h1n : 1 < n := by omega
    have h := J_telescope hn (by norm_num : 1 ≤ 1) h1n hk hk2
    have e0 : (1 : ℕ) - 1 = 0 := rfl
    rw [e0] at h
    linarith
  | succ j hj1j ih =>
    have hk1 : 1 ≤ j + 1 := by omega
    have hjn' : j < n := by omega
    rw [Finset.sum_Icc_succ_top hk1, ih hjn']
    have h := J_telescope hn (by omega : 1 ≤ j + 1) (by omega : j + 1 < n)
      hk hk2
    have e : j + 1 - 1 = j := by omega
    rw [e] at h
    linarith

/-- G-sum at `k = n`: telescope below `n`, carry `Gₙ` explicitly. -/
private theorem sum_G_at_n {n : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, Gsum n n m
      = Jcert n n (n - 1) - Jcert n n 0 + Gsum n n n := by
  have e : n - 1 + 1 = n := by omega
  have hsub : ∑ m ∈ Finset.Icc 1 n, Gsum n n m
      = ∑ m ∈ Finset.Icc 1 (n - 1), Gsum n n m + Gsum n n n := by
    have h := Finset.sum_Icc_succ_top (a := 1) (b := n - 1) (f := Gsum n n)
      (by omega : 1 ≤ n - 1 + 1)
    rw [e] at h
    exact h
  rw [hsub]
  by_cases hn1 : n = 1
  · subst hn1
    rw [show (1 : ℕ) - 1 = 0 from rfl,
      Finset.Icc_eq_empty (by norm_num : ¬ 1 ≤ 0), Finset.sum_empty]
    ring
  · have h1 : 1 ≤ n - 1 := by omega
    have h2 : n - 1 < n := by omega
    rw [sum_G_Icc hn hk (by omega) h1 h2]

/-- G-sum at `k = n+1`. -/
private theorem sum_G_top {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 (n + 1), Gsum n (n + 1) m
      = Jcert n (n + 1) (n - 1) - Jcert n (n + 1) 0
        + Gsum n (n + 1) n + Gsum n (n + 1) (n + 1) := by
  have h1 : ∑ m ∈ Finset.Icc 1 (n + 1), Gsum n (n + 1) m
      = ∑ m ∈ Finset.Icc 1 n, Gsum n (n + 1) m + Gsum n (n + 1) (n + 1) := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
  have e : n - 1 + 1 = n := by omega
  have h2 : ∑ m ∈ Finset.Icc 1 n, Gsum n (n + 1) m
      = ∑ m ∈ Finset.Icc 1 (n - 1), Gsum n (n + 1) m + Gsum n (n + 1) n := by
    have h := Finset.sum_Icc_succ_top (a := 1) (b := n - 1)
      (f := Gsum n (n + 1)) (by omega : 1 ≤ n - 1 + 1)
    rw [e] at h
    exact h
  rw [h1, h2]
  by_cases hn1 : n = 1
  · subst hn1
    rw [show (1 : ℕ) - 1 = 0 from rfl,
      Finset.Icc_eq_empty (by norm_num : ¬ 1 ≤ 0), Finset.sum_empty]
    ring
  · have h3 : 1 ≤ n - 1 := by omega
    have h4 : n - 1 < n := by omega
    rw [sum_G_Icc hn (by omega) (by omega) h3 h4]

/-- Master assembly for `1 ≤ k < n`. -/
private theorem asm_lt {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < n) :
    Jcert n k k - Jcert n k 0 + uCertificate n (k - 1) * dterm n k
      + (Wcert n k - Wcert n (k - 1))
      - binomialSummand (n + 1) k + binomialSummand (n - 1) k = 0 := by
  have e1 : n + 1 + k = n + k + 1 := by omega
  have e2 : n - 1 + k = n + k - 1 := by omega
  have e3 : n + (k - 1) = n + k - 1 := by omega
  have e4 : k - 1 + 1 = k := by omega
  have hsubk : (((k - 1 : ℕ)) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hknR : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
  have hle : k ≤ n := Nat.le_of_lt hkn
  have d1 : (n : ℝ) - (k : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have d2 : (n : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
  have d3 : (n : ℝ) + (k : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have d4 : (n : ℝ) - (k : ℝ) + 1 ≠ 0 := ne_of_gt (by linarith)
  have d5 : (k : ℝ) ≠ 0 := ne_of_gt hkR
  have d6 : (n : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
  have d7 : (n : ℝ) + 1 - (k : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have d8 : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have d9 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hC1 : (n.choose k : ℝ) ≠ 0 := by
    have hpos : 0 < n.choose k := Nat.choose_pos hle
    exact_mod_cast ne_of_gt hpos
  have hC2 : (((n + k).choose k : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < (n + k).choose k := Nat.choose_pos (Nat.le_add_left k n)
    exact_mod_cast ne_of_gt hpos
  have hγ : gC n k = -gA n k - gB n k := by
    have h := U_sum_zero hn hk (by omega)
    linarith
  have powk : (-1 : ℝ) ^ k = (-1 : ℝ) ^ (k - 1) * (-1) := by
    have e5 : k - 1 + 1 - 1 = k - 1 := by omega
    rw [← e4, pow_succ, e5]
  have powk1 : (-1 : ℝ) ^ (k + 1) = -(-1 : ℝ) ^ k := by
    rw [pow_succ]
    ring
  unfold Jcert jQ0 jQ1 hA1 hA2
  rw [hγ]
  unfold gA gB uCertificate Wcert binomialSummand recurrenceCoeff dterm
  rw [e1, e2, e3, hsubk]
  simp only [Nat.cast_zero, pow_zero, Nat.choose_zero_right, sub_zero,
    add_zero, one_mul]
  rw [choose_up_div hle, choose_up_two_div, choose_down_div hn hle,
    choose_down_two_div hn, choose_kpred_div hk hle,
    choose_kpred_two_div hk]
  field_simp
  rw [powk1, powk]
  ring

/-- Master assembly at `k = n`. -/
private theorem asm_eq {n : ℕ} (hn : 1 ≤ n) :
    Jcert n n (n - 1) - Jcert n n 0 + Gsum n n n
      + uCertificate n (n - 1) * dterm n n + (Wcert n n - Wcert n (n - 1))
      - binomialSummand (n + 1) n + binomialSummand (n - 1) n = 0 := by
  have e1 : n + 1 + n = n + n + 1 := by omega
  have e3 : n + (n - 1) = n + n - 1 := by omega
  have en : n - 1 + 1 = n := by omega
  have hsubn : (((n - 1 : ℕ)) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hγ0 : gC n n = 0 := by
    unfold gC
    rw [binomialSummand_eq_zero (by omega : n - 1 < n)]
    ring
  have hβ : gB n n = -gA n n := by
    have h := U_sum_zero hn hn (by omega : n ≤ n + 1)
    linarith
  have j1 : (n : ℝ) + ((n : ℝ) - 1) + 1 ≠ 0 := ne_of_gt (by linarith)
  have j2 : (n : ℝ) - ((n : ℝ) - 1) ≠ 0 := ne_of_gt (by linarith)
  have k1 : (n : ℝ) - (n : ℝ) + 1 ≠ 0 := ne_of_gt (by linarith)
  have k2 : (n : ℝ) + (n : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have u1 : (n : ℝ) + 1 - (n : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have u2 : (n : ℝ) + (n : ℝ) + 1 ≠ 0 := by positivity
  have d6 : (n : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
  have d8 : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have d9 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hC2n : (((n + n).choose n : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < (n + n).choose n := Nat.choose_pos (Nat.le_add_left n n)
    exact_mod_cast ne_of_gt hpos
  have pown : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - 1) * (-1) := by
    have e5 : n - 1 + 1 - 1 = n - 1 := by omega
    rw [← en, pow_succ, e5]
  have pown1 : (-1 : ℝ) ^ (n + 1) = -(-1 : ℝ) ^ n := by
    rw [pow_succ]
    ring
  unfold Jcert Gsum jQ0 jQ1 hA1 hA2
  rw [hγ0, hβ, binomialSummand_eq_zero (by omega : n - 1 < n)]
  simp only [zero_mul, add_zero]
  unfold gA uCertificate Wcert binomialSummand recurrenceCoeff dterm
  rw [e1, e3, hsubn]
  simp only [Nat.cast_zero, pow_zero, Nat.choose_zero_right, sub_zero,
    add_zero, one_mul]
  rw [choose_up_div (le_rfl : n ≤ n), choose_up_two_div,
    choose_kpred_div hn (le_rfl : n ≤ n), choose_kpred_two_div hn]
  simp only [Nat.choose_self]
  field_simp
  rw [pown1, pown]
  ring

/-- Master assembly at `k = n+1`. -/
private theorem asm_top {n : ℕ} (hn : 1 ≤ n) :
    Jcert n (n + 1) (n - 1) - Jcert n (n + 1) 0
      + Gsum n (n + 1) n + Gsum n (n + 1) (n + 1)
      + uCertificate n ((n + 1) - 1) * dterm n (n + 1)
      + (Wcert n (n + 1) - Wcert n ((n + 1) - 1))
      - binomialSummand (n + 1) (n + 1) + binomialSummand (n - 1) (n + 1) = 0 := by
  have e1 : n + 1 + n = n + n + 1 := by omega
  have e3 : n + (n - 1) = n + n - 1 := by omega
  have e4 : n + 1 + (n + 1) = 2 * n + 2 := by omega
  have e5 : n + n = 2 * n := by omega
  have e01 : n + 1 - 1 = n := by omega
  have en : n - 1 + 1 = n := by omega
  have hsubn : (((n - 1 : ℕ)) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hγ0 : gC n (n + 1) = 0 := by
    unfold gC
    rw [binomialSummand_eq_zero (by omega : n - 1 < n + 1)]
    ring
  have hβ : gB n (n + 1) = -gA n (n + 1) := by
    have h := U_sum_zero hn (by omega : 1 ≤ n + 1) (le_rfl : n + 1 ≤ n + 1)
    linarith
  have j1 : (n : ℝ) + ((n : ℝ) - 1) + 1 ≠ 0 := ne_of_gt (by linarith)
  have j2 : (n : ℝ) - ((n : ℝ) - 1) ≠ 0 := ne_of_gt (by linarith)
  have k1 : (n : ℝ) - (n : ℝ) + 1 ≠ 0 := ne_of_gt (by linarith)
  have k2 : (n : ℝ) + (n : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have u1 : (n : ℝ) + 1 - (n : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have u2 : (n : ℝ) + (n : ℝ) + 1 ≠ 0 := by positivity
  have d6 : (n : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
  have d8 : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have d9 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hC2n : (((2 * n).choose n : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < (2 * n).choose n := Nat.choose_pos (by omega : n ≤ 2 * n)
    exact_mod_cast ne_of_gt hpos
  have pown : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - 1) * (-1) := by
    have e6 : n - 1 + 1 - 1 = n - 1 := by omega
    rw [← en, pow_succ, e6]
  have pown1 : (-1 : ℝ) ^ (n + 1) = -(-1 : ℝ) ^ n := by
    rw [pow_succ]
    ring
  have pown2 : (-1 : ℝ) ^ (n + 1 + 1) = (-1 : ℝ) ^ n := by
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, pow_succ, pown1]
    ring
  unfold Jcert Gsum jQ0 jQ1 hA1 hA2
  rw [hγ0, hβ]
  unfold gA
  rw [uCertificate_top n, binomialSummand_eq_zero (by omega : n < n + 1),
    binomialSummand_eq_zero (by omega : n - 1 < n + 1),
    dterm_eq_zero_of_gt (by omega : n < n + 1),
    Wcert_eq_zero_of_gt (by omega : n < n + 1)]
  simp only [zero_mul, mul_zero, add_zero, zero_sub]
  unfold uCertificate Wcert binomialSummand dterm
  rw [e1, e3, e4, e01, hsubn]
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, pow_zero,
    Nat.choose_zero_right, sub_zero, add_zero, one_mul]
  rw [choose_up_div (le_rfl : n ≤ n), choose_up_two_div,
    choose_kpred_div hn (le_rfl : n ≤ n), choose_kpred_two_div hn, e5,
    choose_top_ratio hn]
  simp only [Nat.choose_self]
  field_simp
  rw [pown2, pown1, pown]
  ring

private theorem z_succ (n : ℕ) : cubicPartialSum (n + 1) = cubicPartialSum n + 1 / ((n : ℝ) + 1) ^ 3 := by
  have c : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [cubicPartialSum_eq_sum, cubicPartialSum_eq_sum]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), c]

private theorem z_pred {n : ℕ} (hn : 1 ≤ n) : cubicPartialSum n = cubicPartialSum (n - 1) + 1 / (n : ℝ) ^ 3 := by
  have h := z_succ (n - 1)
  have e : n - 1 + 1 = n := by omega
  have c2 : (((n - 1 : ℕ)) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]; ring
  rw [e, c2] at h
  exact h

/-- V-certificate at `k = 0`. -/
private theorem V_cert_zero {n : ℕ} (hn : 1 ≤ n) :
    Vcert n 0 = ((n : ℝ) + 1) ^ 3 * mu (n + 1) 0 - recurrenceCoeff n * mu n 0
      + (n : ℝ) ^ 3 * mu (n - 1) 0 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hz1 : cubicPartialSum (n + 1) = cubicPartialSum n + 1 / ((n : ℝ) + 1) ^ 3 := z_succ n
  have hz2 : cubicPartialSum (n - 1) = cubicPartialSum n - 1 / (n : ℝ) ^ 3 := by
    have h := z_pred hn; linarith
  have hU := uCertificate_zero (n := n)
  simp only [binomialSummand_zero] at hU
  have e1 : ((n : ℝ) + 1) ^ 3 * (1 / ((n : ℝ) + 1) ^ 3) = 1 :=
    mul_one_div_cancel (by positivity)
  have e2 : (n : ℝ) ^ 3 * (1 / (n : ℝ) ^ 3) = 1 :=
    mul_one_div_cancel (by positivity)
  unfold Vcert
  simp only [ssum_zero, Wcert_zero, mu_zero]
  rw [hz1, hz2]
  linear_combination (cubicPartialSum n) * hU - e1 + e2

/-- Master m-sum identity for `1 ≤ k ≤ n+1`. -/
private theorem master {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    (∑ m ∈ Finset.Icc 1 k, Gsum n k m) + uCertificate n (k - 1) * dterm n k
      + (Wcert n k - Wcert n (k - 1))
      - binomialSummand (n + 1) k + binomialSummand (n - 1) k = 0 := by
  by_cases hlt : k < n
  · rw [sum_G_Icc hn hk (by omega) hk (by omega)]
    exact asm_lt hn hk hlt
  · by_cases heq : k = n
    · subst heq
      rw [sum_G_at_n hn hk]
      exact asm_eq hn
    · have e : k = n + 1 := by omega
      subst e
      rw [sum_G_top hn]
      exact asm_top hn

/-- V-certificate (difference form) for `1 ≤ k ≤ n+1`. -/
private theorem V_cert {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    Vcert n k - Vcert n (k - 1) = ((n : ℝ) + 1) ^ 3 * mu (n + 1) k
      - recurrenceCoeff n * mu n k + (n : ℝ) ^ 3 * mu (n - 1) k := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hM := master hn hk hkn
  have hU : uCertificate n k - uCertificate n (k - 1)
      = ((n : ℝ) + 1) ^ 3 * binomialSummand (n + 1) k - recurrenceCoeff n * binomialSummand n k
        + (n : ℝ) ^ 3 * binomialSummand (n - 1) k := by
    by_cases hle : k ≤ n
    · exact uCertificate_sub_pred hn hk hle
    · have e : k = n + 1 := by omega
      subst e
      exact uCertificate_sub_at_top hn
  have hS : (∑ m ∈ Finset.Icc 1 k, Gsum n k m)
      = gA n k * ssum n k + gB n k * ssum (n + 1) k
        + gC n k * ssum (n - 1) k := by
    simp only [Gsum, ssum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsplit : uCertificate n k * ssum n k - uCertificate n (k - 1) * ssum n (k - 1)
      = (uCertificate n k - uCertificate n (k - 1)) * ssum n k
        + uCertificate n (k - 1) * dterm n k := by
    have hs : ssum n k = ssum n (k - 1) + dterm n k := by
      have h := Finset.sum_Icc_succ_top (a := 1) (b := k - 1)
        (f := dterm n) (by omega : 1 ≤ k - 1 + 1)
      have e : k - 1 + 1 = k := by omega
      rw [e] at h
      unfold ssum
      exact h
    linear_combination (uCertificate n (k - 1)) * hs
  have hz1 : cubicPartialSum (n + 1) = cubicPartialSum n + 1 / ((n : ℝ) + 1) ^ 3 := z_succ n
  have hz2 : cubicPartialSum (n - 1) = cubicPartialSum n - 1 / (n : ℝ) ^ 3 := by
    have h := z_pred hn; linarith
  have e1 : ((n : ℝ) + 1) ^ 3 * (1 / ((n : ℝ) + 1) ^ 3) = 1 :=
    mul_one_div_cancel (by positivity)
  have e2 : (n : ℝ) ^ 3 * (1 / (n : ℝ) ^ 3) = 1 :=
    mul_one_div_cancel (by positivity)
  have hα : gA n k = (uCertificate n k - uCertificate n (k - 1)) + recurrenceCoeff n * binomialSummand n k := rfl
  have hβ : gB n k = -((n : ℝ) + 1) ^ 3 * binomialSummand (n + 1) k := rfl
  have hγ : gC n k = -(n : ℝ) ^ 3 * binomialSummand (n - 1) k := rfl
  unfold Vcert mu
  rw [hz1, hz2]
  linear_combination hM - hS + hsplit + (cubicPartialSum n) * hU
    - (ssum n k) * hα - (ssum (n + 1) k) * hβ - (ssum (n - 1) k) * hγ
    - (binomialSummand (n + 1) k) * e1 + (binomialSummand (n - 1) k) * e2

private theorem sum_Icc_shift (N : ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 N, g k) = ∑ j ∈ Finset.range N, g (j + 1) := by
  induction N with
  | zero =>
    rw [Finset.Icc_eq_empty (by norm_num : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty,
      Finset.range_zero, Finset.sum_empty]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1),
      Finset.sum_range_succ, ih]

private theorem sum_mu_eq_b (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), mu N k = b N := by
  have h1 : (∑ k ∈ Finset.range (N + 1), binomialSummand N k * (cubicPartialSum N + ssum N k))
      = (∑ k ∈ Finset.range (N + 1), binomialSummand N k) * cubicPartialSum N
        + ∑ k ∈ Finset.range (N + 1), binomialSummand N k * ssum N k := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h2 : (∑ k ∈ Finset.range (N + 1), binomialSummand N k * ssum N k)
      = ∑ k ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 k, companionSummand N k m := by
    have h3 : ∀ k ∈ Finset.Icc 1 N, binomialSummand N k * ssum N k
        = ∑ m ∈ Finset.Icc 1 k, companionSummand N k m := by
      intro k _
      unfold ssum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      exact (bterm_eq_lam_mul_dterm N k m).symm
    rw [Finset.sum_range_succ']
    simp only [binomialSummand_zero N, ssum_zero N, mul_zero, add_zero]
    rw [← sum_Icc_shift N (fun k => binomialSummand N k * ssum N k)]
    exact Finset.sum_congr rfl h3
  unfold mu
  rw [b_def]
  rw [a_eq_sum, h1, h2]

private theorem sum_mu_succ (n : ℕ) :
    ∑ k ∈ Finset.range (n + 2), mu (n + 1) k = b (n + 1) := by
  have e : n + 2 = n + 1 + 1 := by omega
  rw [e]
  exact sum_mu_eq_b (n + 1)

private theorem sum_mu_self (n : ℕ) : ∑ k ∈ Finset.range (n + 2), mu n k = b n := by
  have e : n + 2 = (n + 1) + 1 := by omega
  rw [e, Finset.sum_range_succ, mu_eq_zero_of_gt (by omega : n < n + 1),
    add_zero]
  exact sum_mu_eq_b n

private theorem sum_mu_pred {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 2), mu (n - 1) k = b (n - 1) := by
  have hsub : Finset.range (n - 1 + 1) ⊆ Finset.range (n + 2) := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  have h0 : ∀ x ∈ Finset.range (n + 2), x ∉ Finset.range (n - 1 + 1) →
      mu (n - 1) x = 0 := by
    intro x hx hx2
    simp only [Finset.mem_range, not_lt] at hx hx2
    apply mu_eq_zero_of_gt
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hx2
  have h := (Finset.sum_subset hsub h0).symm
  rw [sum_mu_eq_b (n - 1)] at h
  exact h

private theorem V_telescope (n m : ℕ) :
    ∑ j ∈ Finset.range m, (Vcert n (j + 1) - Vcert n j)
      = Vcert n m - Vcert n 0 := by
  exact Finset.sum_range_sub (Vcert n) m

/-- For `1 ≤ n`, the three-term recurrence for `b`:
`(n + 1) ^ 3 * b (n + 1) - (34 * n ^ 3 + 51 * n ^ 2 + 27 * n + 5) * b n + n ^ 3 * b (n - 1) = 0`. -/
theorem b_recurrence {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1) ^ 3 * b (n + 1) - recurrenceCoeff n * b n
      + (n : ℝ) ^ 3 * b (n - 1) = 0 := by
  have hLHS : ∑ k ∈ Finset.range (n + 2),
        (((n : ℝ) + 1) ^ 3 * mu (n + 1) k - recurrenceCoeff n * mu n k
          + (n : ℝ) ^ 3 * mu (n - 1) k)
      = ((n : ℝ) + 1) ^ 3 * b (n + 1) - recurrenceCoeff n * b n
        + (n : ℝ) ^ 3 * b (n - 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_mu_succ n, sum_mu_self n,
      sum_mu_pred hn]
  have hmid : ∀ j ∈ Finset.range (n + 1),
        (((n : ℝ) + 1) ^ 3 * mu (n + 1) (j + 1) - recurrenceCoeff n * mu n (j + 1)
          + (n : ℝ) ^ 3 * mu (n - 1) (j + 1))
        = Vcert n (j + 1) - Vcert n j := by
    intro j hj
    simp only [Finset.mem_range] at hj
    have h := (V_cert hn (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ n + 1)).symm
    rwa [show j + 1 - 1 = j from by omega] at h
  have h0 : (((n : ℝ) + 1) ^ 3 * mu (n + 1) 0 - recurrenceCoeff n * mu n 0
      + (n : ℝ) ^ 3 * mu (n - 1) 0) = Vcert n 0 := (V_cert_zero hn).symm
  have hcongr : ∑ j ∈ Finset.range (n + 1),
        (((n : ℝ) + 1) ^ 3 * mu (n + 1) (j + 1) - recurrenceCoeff n * mu n (j + 1)
          + (n : ℝ) ^ 3 * mu (n - 1) (j + 1))
      = ∑ j ∈ Finset.range (n + 1), (Vcert n (j + 1) - Vcert n j) :=
    Finset.sum_congr rfl hmid
  calc ((n : ℝ) + 1) ^ 3 * b (n + 1) - recurrenceCoeff n * b n
        + (n : ℝ) ^ 3 * b (n - 1)
      = ∑ k ∈ Finset.range (n + 2),
          (((n : ℝ) + 1) ^ 3 * mu (n + 1) k - recurrenceCoeff n * mu n k
            + (n : ℝ) ^ 3 * mu (n - 1) k) := hLHS.symm
    _ = (∑ j ∈ Finset.range (n + 1),
            (((n : ℝ) + 1) ^ 3 * mu (n + 1) (j + 1) - recurrenceCoeff n * mu n (j + 1)
              + (n : ℝ) ^ 3 * mu (n - 1) (j + 1)))
          + (((n : ℝ) + 1) ^ 3 * mu (n + 1) 0 - recurrenceCoeff n * mu n 0
            + (n : ℝ) ^ 3 * mu (n - 1) 0) := by rw [Finset.sum_range_succ']
    _ = (Vcert n (n + 1) - Vcert n 0) + Vcert n 0 := by
        rw [hcongr, V_telescope n (n + 1), h0]
    _ = 0 := by rw [Vcert_top n, sub_add_cancel]

end Apery
