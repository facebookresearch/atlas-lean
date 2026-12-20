/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.ArithmeticFunction.HBCCalibrating
public import MathlibExt.NumberTheory.ArithmeticFunction.HBCFirstElementBounds
public import MathlibExt.NumberTheory.ArithmeticFunction.HBCHalfPrimeProductBounds
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectDickson
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectMinFac
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSteuerwald
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectHBCAdmissible
public import MathlibExt.NumberTheory.ArithmeticFunction.HBCThreeQuarterProductBound
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Product bound for HBC-admissible tuples at $7/10$

We prove `MetaMathlibExt.hbcAdmissible_seven_tenths_prod_le`: if $k \ge 3$ and
$y_1 < \dots < y_k$ are positive integers with
$\prod_{i=1}^{k} (1 - 1/y_i) \le 7/10 < \prod_{i=1}^{k-1} (1 - 1/y_i)$, then
$\prod_{i=1}^{k} y_i \le \frac{2}{7}\bigl(\sqrt{15}^{\,2^k} - \sqrt{15}^{\,2^{k-1}}\bigr)$.

The strict prefix inequality forces $y_1 \ge 4$. If $y_1 = 4$, the tail $y_2, \dots, y_k$ is
HBC-admissible for $14/15$, and Stone's prefix estimate for it gives the bound. If $y_1 \ge 5$, the
prefix estimate for the whole tuple at $\alpha = 10/3$ yields an index $\kappa$. Here
$\kappa = 1$ is impossible, $\kappa \ge 3$ gives the bound directly since
$3 \alpha^{8} \le 15^4$, and $\kappa = 2$ leaves four pairs $(y_1, y_2)$, each handled by the
prefix estimate for the tail $y_3, \dots, y_k$.

## References

* Andrew Stone, *Improved Upper Bounds for Odd Perfect Numbers -- Part I*, INTEGERS 24 (2024),
  Article A114, Lemma 4.
-/

namespace MetaMathlibExt

open Finset

section Helpers

private theorem prod_Icc_shift (f : ℕ → ℝ) (j n : ℕ) :
    ∏ i ∈ Icc (j + 1) n, f i = ∏ i ∈ range (n - j), f (j + 1 + i) := by
  rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, show n + 1 - (j + 1) = n - j by omega]

private theorem prod_Icc_split (f : ℕ → ℝ) {j n : ℕ} (h : j ≤ n) :
    ∏ i ∈ Icc 1 n, f i = (∏ i ∈ Icc 1 j, f i) * ∏ i ∈ Icc (j + 1) n, f i := by
  simp only [← Ico_add_one_right_eq_Icc]
  exact (prod_Ico_consecutive _ (by omega) (by omega)).symm

private theorem lift_pow' {j₀ κ : ℕ} {d α c : ℝ} (hj₀ : j₀ ≤ κ) (hd : 1 ≤ d) (hα : 0 ≤ α)
    (hc : d * α ^ 2 ^ j₀ ≤ c ^ 2 ^ j₀) : d * α ^ 2 ^ κ ≤ c ^ 2 ^ κ := by
  obtain ⟨s, rfl⟩ : ∃ s, κ = j₀ + s := ⟨κ - j₀, by omega⟩
  rw [pow_add, pow_mul, pow_mul]
  calc d * (α ^ 2 ^ j₀) ^ 2 ^ s ≤ d ^ 2 ^ s * (α ^ 2 ^ j₀) ^ 2 ^ s := by
        gcongr
        exact le_self_pow₀ hd (by positivity)
    _ = (d * α ^ 2 ^ j₀) ^ 2 ^ s := (mul_pow _ _ _).symm
    _ ≤ (c ^ 2 ^ j₀) ^ 2 ^ s := pow_le_pow_left₀ (by positivity) hc _

/-- The prefix estimate for a tail $y_{j+1}, \dots, y_k$ that is HBC-admissible for
$A/(A + D)$, transferred to a base $c$ with $D ((A + D)/D)^2 \le c^2$. -/
private theorem tail_bound (k j A D : ℕ) (hj : j < k) (hA : 0 < A) (hD : 0 < D) (y : ℕ → ℕ)
    (hy : 0 < y (j + 1)) (hmono : ∀ i, j + 1 ≤ i → i < k → y i < y (i + 1))
    (hle : ∏ i ∈ Icc (j + 1) k, (1 - 1 / (y i : ℝ)) ≤ (A : ℝ) / (A + D))
    (hlt : (A : ℝ) / (A + D) < ∏ i ∈ Icc (j + 1) (k - 1), (1 - 1 / (y i : ℝ)))
    {c : ℝ} (hc : (D : ℝ) * (((A : ℝ) + D) / D) ^ 2 ≤ c ^ 2) :
    (A : ℝ) * ∏ i ∈ Icc (j + 1) k, (y i : ℝ) ≤ c ^ 2 ^ (k - j) - c ^ 2 ^ (k - j - 1) := by
  rw [prod_Icc_shift] at hle hlt ⊢
  rw [show k - 1 - j = k - j - 1 by omega] at hlt
  obtain ⟨κ, hκ1, hκm, -, hκlt, hκeq⟩ :=
    hbcAdmissible_exists_prefix_bound (k - j) A D (fun i => y (j + 1 + i)) hA hD (by omega)
      (fun i hi => by simpa only [Nat.add_assoc] using hmono (j + 1 + i) (by omega) (by omega))
      (by simpa using hy) hle hlt
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hα : (1 : ℝ) ≤ ((A : ℝ) + D) / D := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact hbcAdmissible_range_bound hκ1 hκm hD1 hα hκlt hκeq
    (lift_pow' (j₀ := 1) hκ1 hD1 (by positivity) (by rw [pow_one]; exact hc))

private theorem sqrt_fifteen_pow (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt 15 ^ 2 ^ n = (15 : ℝ) ^ 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ', pow_mul, Real.sq_sqrt (by norm_num)]

end Helpers

@[expose] public section

/-- **Product bound for HBC-admissible tuples at $7/10$.** Let $k \ge 3$ and let
$y_1 < y_2 < \dots < y_k$ be positive integers with
$\prod_{i=1}^{k} (1 - 1/y_i) \le 7/10 < \prod_{i=1}^{k-1} (1 - 1/y_i)$. Then
$\prod_{i=1}^{k} y_i \le \frac{2}{7}\bigl(\sqrt{15}^{\,2^k} - \sqrt{15}^{\,2^{k-1}}\bigr)$.

Source: Andrew Stone, *Improved Upper Bounds for Odd Perfect Numbers -- Part I*, INTEGERS 24
(2024), Article A114, Lemma 4. -/
public theorem hbcAdmissible_seven_tenths_prod_le (k : ℕ) (hk : 3 ≤ k) (y : ℕ → ℕ) (hy0 : 0 < y 1)
    (hmono : ∀ i, 1 ≤ i → i < k → y i < y (i + 1))
    (hle : ∏ i ∈ Finset.Icc 1 k, (1 - 1 / (y i : ℝ)) ≤ 7 / 10)
    (hlt : 7 / 10 < ∏ i ∈ Finset.Icc 1 (k - 1), (1 - 1 / (y i : ℝ))) :
    ∏ i ∈ Finset.Icc 1 k, (y i : ℝ) ≤
      2 / 7 * (Real.sqrt 15 ^ 2 ^ k - Real.sqrt 15 ^ 2 ^ (k - 1))
    := by
  have hfac0 (i : ℕ) : 0 ≤ 1 - 1 / (y i : ℝ) := Nat.one_sub_one_div_cast_nonneg _
  have hfac1 (i : ℕ) : 1 - 1 / (y i : ℝ) ≤ 1 := sub_le_self _ (by positivity)
  have htail_le_one (j n : ℕ) : ∏ i ∈ Icc (j + 1) n, (1 - 1 / (y i : ℝ)) ≤ 1 :=
    prod_le_one₀ (fun i _ => hfac0 i) (fun i _ => hfac1 i)
  -- The strict prefix inequality bounds every prefix product from below.
  have hprefix (j : ℕ) (hj : j ≤ k - 1) : 7 / 10 < ∏ i ∈ Icc 1 j, (1 - 1 / (y i : ℝ)) := by
    rw [prod_Icc_split _ hj] at hlt
    exact hlt.trans_le (mul_le_of_le_one_right (prod_nonneg fun i _ => hfac0 i)
      (htail_le_one j (k - 1)))
  have hP1 : ∏ i ∈ Icc 1 1, (1 - 1 / (y i : ℝ)) = 1 - 1 / (y 1 : ℝ) := by
    rw [Icc_self, prod_singleton]
  have hP2 : ∏ i ∈ Icc 1 2, (1 - 1 / (y i : ℝ)) =
      (1 - 1 / (y 1 : ℝ)) * (1 - 1 / (y 2 : ℝ)) := by
    rw [prod_Icc_split _ (show 1 ≤ 2 by omega), Icc_self, prod_singleton, Icc_self,
      prod_singleton]
  have hy4 : 4 ≤ y 1 := by
    have h := hprefix 1 (by omega)
    rw [hP1] at h
    by_contra! h3
    have hyR : (0 : ℝ) < y 1 := by exact_mod_cast hy0
    have h3R : (y 1 : ℝ) ≤ 3 := by exact_mod_cast (show y 1 ≤ 3 by omega)
    have := one_div_le_one_div_of_le hyR h3R
    linarith
  have hge (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) : y 1 ≤ y i := by
    induction i with
    | zero => omega
    | succ i ih =>
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact le_rfl
      · exact (ih hi (by omega)).trans (hmono i hi (by omega)).le
  have hPpos (j : ℕ) (hj : j ≤ k) : 0 < ∏ i ∈ Icc 1 j, (1 - 1 / (y i : ℝ)) := by
    refine prod_pos fun i hi => ?_
    obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
    have hyi : (4 : ℝ) ≤ y i := by exact_mod_cast hy4.trans (hge i hi1 (by omega))
    have : 1 / (y i : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hyi
    linarith
  have hF0 : 0 ≤ Real.sqrt 15 ^ 2 ^ k - Real.sqrt 15 ^ 2 ^ (k - 1) := by
    have hs1 : 1 ≤ Real.sqrt 15 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact sub_nonneg.mpr (pow_le_pow_right₀ hs1 (Nat.pow_le_pow_right (by norm_num) (by omega)))
  -- Bound through the tail after a prefix of length `j`.
  have key (j A D : ℕ) (hj1 : 1 ≤ j) (hjk : j < k) (hA : 0 < A) (hD : 0 < D)
      (hratio : (A : ℝ) / (A + D) = 7 / 10 / ∏ i ∈ Icc 1 j, (1 - 1 / (y i : ℝ)))
      (hc : (D : ℝ) * (((A : ℝ) + D) / D) ^ 2 ≤ ((15 : ℝ) ^ 2 ^ (j - 1)) ^ 2)
      (hr : 7 * ∏ i ∈ Icc 1 j, (y i : ℝ) ≤ 2 * A) :
      ∏ i ∈ Finset.Icc 1 k, (y i : ℝ) ≤
        2 / 7 * (Real.sqrt 15 ^ 2 ^ k - Real.sqrt 15 ^ 2 ^ (k - 1)) := by
    have hP := hPpos j hjk.le
    have htle : ∏ i ∈ Icc (j + 1) k, (1 - 1 / (y i : ℝ)) ≤ (A : ℝ) / (A + D) := by
      rw [prod_Icc_split _ hjk.le] at hle
      rw [hratio, le_div_iff₀ hP]
      linarith
    have htlt : (A : ℝ) / (A + D) < ∏ i ∈ Icc (j + 1) (k - 1), (1 - 1 / (y i : ℝ)) := by
      have h := hlt
      rw [prod_Icc_split _ (show j ≤ k - 1 by omega)] at h
      rw [hratio, div_lt_iff₀ hP]
      linarith
    have hb := tail_bound k j A D hjk hA hD y (by have := hge (j + 1) (by omega) (by omega); omega)
      (fun i hi hik => hmono i (by omega) hik) htle htlt hc
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, show j - 1 + (k - j) = k - 1 by omega,
      show j - 1 + (k - j - 1) = k - 1 - 1 by omega, ← sqrt_fifteen_pow k (by omega),
      ← sqrt_fifteen_pow (k - 1) (by omega)] at hb
    rw [prod_Icc_split _ hjk.le]
    have hT0 : 0 ≤ ∏ i ∈ Icc (j + 1) k, (y i : ℝ) := prod_nonneg fun i _ => by positivity
    have := mul_le_mul_of_nonneg_right hr hT0
    nlinarith
  rcases Nat.eq_or_lt_of_le hy4 with h4 | h5
  · -- The tail after `y 1 = 4` is HBC-admissible for `14/15`.
    refine key 1 14 1 le_rfl (by omega) (by norm_num) (by norm_num) ?_ (by norm_num) ?_
    · rw [hP1, ← h4]
      norm_num
    · rw [Icc_self, prod_singleton, ← h4]
      norm_num
  · have hI (f : ℕ → ℝ) (n : ℕ) : ∏ i ∈ Icc 1 n, f i = ∏ i ∈ range n, f (1 + i) := by
      rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    have hle' : ∏ i ∈ range k, (1 - 1 / (y (1 + i) : ℝ)) ≤
        ((7 : ℕ) : ℝ) / ((7 : ℕ) + (3 : ℕ)) := by
      have h := hle
      rw [hI] at h
      convert h using 1
      norm_num
    have hlt' : ((7 : ℕ) : ℝ) / ((7 : ℕ) + (3 : ℕ)) <
        ∏ i ∈ range (k - 1), (1 - 1 / (y (1 + i) : ℝ)) := by
      have h := hlt
      rw [hI] at h
      convert h using 1
      norm_num
    obtain ⟨κ, hκ1, hκk, hpre, hκlt, hκeq⟩ :=
      hbcAdmissible_exists_prefix_bound k 7 3 (fun i => y (1 + i)) (by norm_num) (by norm_num)
        (by omega)
        (fun i hi => by simpa only [Nat.add_assoc] using hmono (1 + i) (by omega) (by omega))
        (by simpa using hy0) hle' hlt'
    have hy5 : (5 : ℝ) ≤ y 1 := by exact_mod_cast h5
    rcases Nat.lt_or_ge κ 3 with hκ3 | hκ3
    · interval_cases κ
      · -- A prefix of length one would force `y 1 ≤ 4`.
        rw [prod_range_one] at hpre
        norm_num at hpre
        linarith
      · -- A prefix of length two leaves four pairs `(y 1, y 2)`.
        rw [prod_range_succ, prod_range_one] at hpre
        norm_num at hpre
        have h12 : y 1 < y 2 := hmono 1 le_rfl (by omega)
        have hab : y 1 * y 2 ≤ 52 := by
          have : ((y 1 * y 2 : ℕ) : ℝ) < 53 := by push_cast; nlinarith
          exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
        have hpair : 10 * y 1 + 10 * y 2 < 3 * (y 1 * y 2) + 10 := by
          have h := hprefix 2 (by omega)
          rw [hP2] at h
          have hy2 : (0 : ℝ) < y 2 := by exact_mod_cast (show 0 < y 2 by omega)
          have hy1 : (0 : ℝ) < y 1 := by exact_mod_cast hy0
          rw [one_sub_div hy1.ne', one_sub_div hy2.ne', div_mul_div_comm,
            lt_div_iff₀ (by positivity)] at h
          have : ((10 * y 1 + 10 * y 2 : ℕ) : ℝ) < ((3 * (y 1 * y 2) + 10 : ℕ) : ℝ) := by
            push_cast
            nlinarith
          exact_mod_cast this
        obtain ⟨a, ha⟩ : ∃ a, y 1 = a := ⟨_, rfl⟩
        obtain ⟨b, hb⟩ : ∃ b, y 2 = b := ⟨_, rfl⟩
        rw [ha, hb] at hab hpair h12
        have h5a : 5 ≤ a := by omega
        have ha7 : a ≤ 7 := by nlinarith
        have hb10 : b ≤ 10 := by nlinarith
        have hcases : (a = 5 ∧ b = 9) ∨ (a = 5 ∧ b = 10) ∨ (a = 6 ∧ b = 7) ∨
            (a = 6 ∧ b = 8) := by
          interval_cases a <;> interval_cases b <;> omega
        have hY : ∏ i ∈ Icc 1 2, (y i : ℝ) = a * b := by
          rw [prod_Icc_split _ (show 1 ≤ 2 by omega), Icc_self, prod_singleton, Icc_self,
            prod_singleton, ha, hb]
        rw [ha, hb] at hP2
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact key 2 315 5 (by omega) (by omega) (by norm_num) (by norm_num)
            (by rw [hP2]; norm_num)
            (by norm_num) (by rw [hY]; norm_num)
        · exact key 2 350 10 (by omega) (by omega) (by norm_num) (by norm_num)
            (by rw [hP2]; norm_num)
            (by norm_num) (by rw [hY]; norm_num)
        · exact key 2 294 6 (by omega) (by omega) (by norm_num) (by norm_num)
            (by rw [hP2]; norm_num)
            (by norm_num) (by rw [hY]; norm_num)
        · exact key 2 336 14 (by omega) (by omega) (by norm_num) (by norm_num)
            (by rw [hP2]; norm_num)
            (by norm_num) (by rw [hY]; norm_num)
    · -- A prefix of length at least three gives the bound with base `√15`.
      have hs8 : Real.sqrt 15 ^ 2 ^ 3 = (15 : ℝ) ^ 4 := by
        rw [sqrt_fifteen_pow 3 (by norm_num)]
        norm_num
      have hc3 : ((3 : ℕ) : ℝ) * ((((7 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / ((3 : ℕ) : ℝ)) ^ 2 ^ 3 ≤
          Real.sqrt 15 ^ 2 ^ 3 := by
        rw [hs8]
        norm_num
      have h := hbcAdmissible_range_bound hκ1 hκk (by norm_num) (by norm_num) hκlt hκeq
        (lift_pow' hκ3 (by norm_num) (by positivity) hc3)
      rw [← hI (fun i => (y i : ℝ)) k] at h
      norm_num at h
      linarith

end

end MetaMathlibExt
