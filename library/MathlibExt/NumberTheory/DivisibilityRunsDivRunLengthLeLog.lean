/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import MathlibExt.NumberTheory.DivRunCountFour
public import MathlibExt.NumberTheory.DivRunCountOne
public import MathlibExt.NumberTheory.DivisibilityRuns
public import MathlibExt.NumberTheory.GeneralizedTribonacciBasis
public import MathlibExt.NumberTheory.DivisibilityRunsGibonacciNumberEqFib
public import MathlibExt.NumberTheory.DivisibilityRunsDivRunCountTwo
public import MathlibExt.NumberTheory.DivisibilityRunsDivRunCountThree
public import MathlibExt.NumberTheory.DivisibilityRunsGibonacciGeneralizedTribonacciGrowthBounds
public import MathlibExt.NumberTheory.DivisibilityRunsNoInfiniteRun

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divisibility runs have logarithmic length

This module proves `MetaMathlibExt.divRun_length_le_log` by bounding the integer quotients
in a finite divisibility run and propagating three consecutive zero terms backwards.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

private lemma initial_abs_le {B : ℕ} {z : ℤ} (hz : z ∈ Set.Icc (-(B : ℤ)) B) :
    |(z : ℝ)| ≤ (B : ℝ) := by
  apply abs_le.mpr
  constructor
  · exact_mod_cast hz.1
  · exact_mod_cast hz.2

private lemma log_absorption (t d : ℝ) (hd : 0 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℕ, 2 ≤ B → t + d * Real.log B ≤ K * Real.log B := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K := (|t| + 1) / Real.log 2 + d + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, fun B hB => ?_⟩
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hlog : Real.log 2 ≤ Real.log B := Real.log_le_log (by norm_num) hB2
  have hmul := mul_le_mul_of_nonneg_left hlog
    (le_of_lt (div_pos (by positivity : 0 < |t| + 1) h2))
  have he : ((|t| + 1) / Real.log 2) * Real.log 2 = |t| + 1 :=
    div_mul_cancel₀ _ h2.ne'
  rw [he] at hmul
  dsimp [K]
  nlinarith [le_abs_self t]

private lemma geometric_threshold (M s : ℝ) (hM : 0 < M) (hs : 0 < s) (hs1 : s < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℕ, 2 ≤ B → ∀ n : ℕ,
      K * Real.log B ≤ (n : ℝ) → M * (B : ℝ) ^ 4 * s ^ n < 1 := by
  obtain ⟨k, hk, hbound⟩ := log_absorption (Real.log M) 4 (by norm_num)
  have hls : Real.log s < 0 := Real.log_neg hs hs1
  let K := (k + 1) / (-Real.log s)
  have hK : 0 < K := div_pos (by linarith) (by linarith)
  refine ⟨K, hK, fun B hB n hn => ?_⟩
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hlogB : 0 < Real.log B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hmul := mul_le_mul_of_nonneg_right hn (show 0 ≤ -Real.log s by linarith)
  have he : K * Real.log B * (-Real.log s) = (k + 1) * Real.log B := by
    dsimp [K]
    field_simp [hls.ne]
  rw [he] at hmul
  have hneg : Real.log M + 4 * Real.log B + (n : ℝ) * Real.log s < 0 := by
    have hb := hbound B hB
    nlinarith
  have hp : 0 < M * (B : ℝ) ^ 4 * s ^ n := by positivity
  apply (Real.log_lt_log_iff hp (by norm_num : (0 : ℝ) < 1)).mp
  rw [Real.log_one, Real.log_mul (mul_pos hM (pow_pos hBpos 4)).ne'
    (pow_pos hs n).ne', Real.log_mul hM.ne' (pow_pos hBpos 4).ne',
    Real.log_pow, Real.log_pow]
  norm_num only [Nat.cast_ofNat] at *
  exact hneg

private lemma tribonacci_upper (a b c : ℤ) (n : ℕ) :
    |(generalizedTribonacci a b c n : ℝ)| ≤
      (|(a : ℝ)| + |(b : ℝ)| + |(c : ℝ)|) * (2 : ℝ) ^ n := by
  let S := |(a : ℝ)| + |(b : ℝ)| + |(c : ℝ)|
  have hS : 0 ≤ S := by dsimp [S]; positivity
  induction n using generalizedTribonacci.induct with
  | case1 =>
    simp only [generalizedTribonacci_zero, pow_zero, mul_one]
    dsimp [S] at *
    linarith [abs_nonneg (b : ℝ), abs_nonneg (c : ℝ)]
  | case2 =>
    simp only [generalizedTribonacci_one, pow_one]
    dsimp [S] at *
    linarith [abs_nonneg (a : ℝ), abs_nonneg (b : ℝ), abs_nonneg (c : ℝ)]
  | case3 =>
    norm_num only [generalizedTribonacci_two, pow_two]
    dsimp [S] at *
    linarith [abs_nonneg (a : ℝ), abs_nonneg (b : ℝ), abs_nonneg (c : ℝ)]
  | case4 n ih₂ ih₁ ih₀ =>
    rw [generalizedTribonacci_add_three]
    push_cast
    have ht := (abs_add_le ((generalizedTribonacci a b c (n + 2) : ℤ) : ℝ)
      (generalizedTribonacci a b c (n + 1) : ℝ))
    have ht' := abs_add_le
      ((generalizedTribonacci a b c (n + 2) : ℝ) +
        (generalizedTribonacci a b c (n + 1) : ℝ))
      (generalizedTribonacci a b c n : ℝ)
    have hpow : (2 : ℝ) ^ (n + 3) = 8 * (2 : ℝ) ^ n := by rw [pow_add]; ring
    have hpow₁ : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_add]; ring
    have hpow₂ : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by rw [pow_add]; ring
    rw [hpow₁] at ih₁
    rw [hpow₂] at ih₂
    rw [hpow]
    change _ ≤ S * (8 * (2 : ℝ) ^ n)
    change _ ≤ S * _ at ih₀ ih₁ ih₂
    nlinarith [mul_nonneg hS (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)]

private lemma initial_zero_of_three_zero (a b c : ℤ) (N : ℕ)
    (h₀ : generalizedTribonacci a b c N = 0)
    (h₁ : generalizedTribonacci a b c (N + 1) = 0)
    (h₂ : generalizedTribonacci a b c (N + 2) = 0) : (a, b, c) = (0, 0, 0) := by
  induction N with
  | zero => simpa using And.intro h₀ (And.intro h₁ h₂)
  | succ N ih =>
    have hrec := generalizedTribonacci_add_three a b c N
    have e₁ : N + 1 + 1 = N + 2 := by omega
    have e₂ : N + 1 + 2 = N + 3 := by omega
    rw [e₁] at h₁
    rw [e₂] at h₂
    have hz : generalizedTribonacci a b c N = 0 := by omega
    exact ih hz h₀ h₁

private lemma finite_run_impossible (x y a b c : ℤ) (L N : ℕ)
    (hrun : IsDivRunUpTo x y a b c L) (hNL : N + 7 < L)
    (hne : (a, b, c) ≠ (0, 0, 0))
    (A D r : ℝ) (hA : 0 < A) (hD : 0 ≤ D) (hr : 1 ≤ r)
    (hgrowth : ∀ n : ℕ, N ≤ n → n < L →
      A * Real.goldenRatio ^ n ≤ |(gibonacciNumber x y n : ℝ)| ∧
        |((generalizedTribonacci a b c n / gibonacciNumber x y n : ℤ) : ℝ)| ≤ D * r ^ n)
    (hsmall : ∀ n : ℕ, N ≤ n → n + 3 < L →
      |((Int.gcd x y : ℕ) : ℝ)| * (4 * (D * r ^ (n + 2))) <
        A * Real.goldenRatio ^ n) : False := by
  let P := gibonacciNumber x y
  let Q := generalizedTribonacci a b c
  let R (n : ℕ) := Q n / P n
  let E (n : ℕ) := R (n + 1) - R (n + 2) - 2 * R n
  let g : ℤ := Int.gcd x y
  have hR (n : ℕ) (hn : n < L) : Q n = P n * R n :=
    (Int.mul_ediv_cancel' (hrun n hn).2).symm
  have hy : y ≠ 0 := (hrun 1 (by omega)).1
  have hg : g ≠ 0 := by
    change (Int.gcd x y : ℤ) ≠ 0
    exact_mod_cast Int.gcd_ne_zero_right (a := x) hy
  have hrelation (n : ℕ) (hn : n + 3 < L) :
      P (n + 3) * (R (n + 3) - R (n + 2) - R n) = P (n + 1) * E n := by
    have ⟨h₂, h₀⟩ : P (n + 2) = P (n + 3) - P (n + 1) ∧
        P n = P (n + 3) - 2 * P (n + 1) := by
      simpa only [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
        Nat.add_sub_cancel] using gibonacciNumber_backward x y (n + 3) (by omega)
    have h : Q (n + 3) = Q (n + 2) + Q (n + 1) + Q n := generalizedTribonacci_add_three a b c n
    rw [hR (n + 3) hn, hR (n + 2) (by omega), hR (n + 1) (by omega), hR n (by omega), h₂, h₀] at h
    dsimp only [E]
    linear_combination h
  have hdvd (n : ℕ) (hn : n + 3 < L) : P (n + 3) ∣ g * E n := by
    have hgcd : Int.gcd (P (n + 3)) (P (n + 1)) = Int.gcd x y := by
      simpa only [show n + 3 - 2 = n + 1 by omega] using
        int_gcd_gibonacciNumber_sub_two x y (n + 3) (by omega)
    have hE : P (n + 3) ∣ P (n + 1) * E n := ⟨_, (hrelation n hn).symm⟩
    change P (n + 3) ∣ (Int.gcd x y : ℤ) * E n
    rw [← hgcd, Int.gcd_eq_gcd_ab, add_mul, mul_right_comm _ _ (E n), mul_right_comm _ _ (E n)]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left hE _)
  have htail (n : ℕ) (hn : N ≤ n) (hnL : n + 3 < L) : E n = 0 := by
    have hbound (i : ℕ) (hi : N ≤ i) (hin : i ≤ n + 2) : |(R i : ℝ)| ≤ D * r ^ (n + 2) :=
      (hgrowth i hi (by omega)).2.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hin) hD)
    obtain ⟨h₀l, h₀u⟩ := abs_le.mp (hbound n hn (by omega))
    obtain ⟨h₁l, h₁u⟩ := abs_le.mp (hbound (n + 1) (by omega) (by omega))
    obtain ⟨h₂l, h₂u⟩ := abs_le.mp (hbound (n + 2) (by omega) le_rfl)
    have hE : |(E n : ℝ)| ≤ 4 * (D * r ^ (n + 2)) := by
      dsimp only [E]
      push_cast
      exact abs_le.mpr ⟨by linarith only [h₀u, h₁l, h₂u], by linarith only [h₀l, h₁u, h₂l]⟩
    have hlt : |((g * E n : ℤ) : ℝ)| < |(P (n + 3) : ℝ)| := calc
      _ = |(g : ℝ)| * |(E n : ℝ)| := by rw [Int.cast_mul, abs_mul]
      _ ≤ |(g : ℝ)| * (4 * (D * r ^ (n + 2))) := mul_le_mul_of_nonneg_left hE (abs_nonneg _)
      _ < A * Real.goldenRatio ^ n := hsmall n hn hnL
      _ ≤ A * Real.goldenRatio ^ (n + 3) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega)) hA.le
      _ ≤ _ := (hgrowth (n + 3) (by omega) hnL).1
    have hz := Int.eq_zero_of_abs_lt_dvd ((abs_dvd _ _).mpr (hdvd n hnL)) (by exact_mod_cast hlt)
    exact (mul_eq_zero.mp hz).resolve_left hg
  have hstep (n : ℕ) (hn : N ≤ n) (hnL : n + 3 < L) : R (n + 3) = R (n + 2) + R n := by
    have h := hrelation n hnL
    rw [htail n hn hnL, mul_zero] at h
    have := (mul_eq_zero.mp h).resolve_left (hrun (n + 3) hnL).1
    omega
  have hzero (n : ℕ) (hn : N ≤ n) (hnL : n + 5 < L) : Q n = 0 := by
    have e₀ := htail n hn (by omega)
    have e₁ := htail (n + 1) (by omega) (by omega)
    have e₂ := htail (n + 2) (by omega) (by omega)
    have s₀ := hstep n hn (by omega)
    have s₁ := hstep (n + 1) (by omega) (by omega)
    norm_num only [E, Nat.add_assoc] at e₀ e₁ e₂ s₁
    have hz : R n = 0 := by omega
    rw [hR n (by omega), hz, mul_zero]
  exact hne (initial_zero_of_three_zero a b c N (hzero N le_rfl (by omega))
    (hzero (N + 1) (by omega) (by omega)) (hzero (N + 2) (by omega) (by omega)))

end Helpers

/-- **Divisibility runs have logarithmic length.** There is a real constant $C > 0$ such that for
every natural number $B \ge 2$, all integers $x, y, a, b, c \in [-B, B]$ with $(x, y) \ne (0, 0)$
and $(a, b, c) \ne (0, 0, 0)$, and every natural number $L$ such that $(x, y, a, b, c)$ has a
divisibility run of length at least $L$, we have $L \le C \log B$. Here a divisibility run of
length at least $L$ means that for every $i < L$ the Gibonacci number $P_i$ with $P_0 = x$,
$P_1 = y$ is nonzero and divides the generalized Tribonacci number $Q_i$ with $Q_0 = a$,
$Q_1 = b$, $Q_2 = c$.

In the paper's notation this is $E(B) \le C \log B$, where $E(B)$ is the maximal run length
over these configurations.

Source: Smirnov, *Finite Divisibility Runs Between Generalized Fibonacci and
Tribonacci Sequences*, INTEGERS 26 (2026), Article A122, Theorem 2
(`integers-2026-A122-thm-2`). -/
public theorem divRun_length_le_log :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 2 ≤ B → ∀ x y a b c : ℤ,
      x ∈ Set.Icc (-(B : ℤ)) B → y ∈ Set.Icc (-(B : ℤ)) B → a ∈ Set.Icc (-(B : ℤ)) B →
      b ∈ Set.Icc (-(B : ℤ)) B → c ∈ Set.Icc (-(B : ℤ)) B →
      (x, y) ≠ (0, 0) → (a, b, c) ≠ (0, 0, 0) →
      ∀ L : ℕ, IsDivRunUpTo x y a b c L → (L : ℝ) ≤ C * Real.log B
    := by
  obtain ⟨_, ⟨c₀, c₁, hc₀, hc₁, hP⟩, _⟩ := gibonacci_generalizedTribonacci_growth_bounds
  let φ := Real.goldenRatio
  have hφ : 0 < φ := Real.goldenRatio_pos
  let α := c₀ * φ / 2
  have hα : 0 < α := by dsimp [α]; positivity
  let r := 2 / φ
  have hr : 1 ≤ r := (le_div_iff₀ hφ).mpr (by simpa using Real.goldenRatio_lt_two.le)
  let s := r / φ
  have hs : 0 < s := by dsimp [s, r]; positivity
  have hs1 : s < 1 := by
    apply (div_lt_one hφ).mpr
    apply (div_lt_iff₀ hφ).mpr
    rw [← pow_two, Real.goldenRatio_sq]
    linarith only [Real.one_lt_goldenRatio]
  let M := 12 * r ^ 2 / α ^ 2
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨k₀, hk₀, hthreshold⟩ :=
    log_absorption (c₁ * (Real.log 2 + 1)) c₁ hc₁.le
  obtain ⟨k₁, hk₁, hgeometric⟩ := geometric_threshold M s hM hs hs1
  let K := max k₀ k₁
  have hK : 0 < K := hk₀.trans_le (le_max_left _ _)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := K + 8 / Real.log 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun B hB x y a b c hx hy ha hb hc hxy habc L hrun => ?_⟩
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hlog : Real.log 2 ≤ Real.log B := Real.log_le_log (by norm_num) hB2
  have hlogpos : 0 < Real.log B := h2.trans_le hlog
  have hxabs := initial_abs_le hx
  have hyabs := initial_abs_le hy
  have haabs := initial_abs_le ha
  have hbabs := initial_abs_le hb
  have hcabs := initial_abs_le hc
  let S := |(x : ℝ)| + |(y : ℝ)|
  have hS : 0 < S := by
    by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := fun hy0 => hxy (by simp [hx0, hy0])
      have hyR : (y : ℝ) ≠ 0 := by exact_mod_cast hy0
      exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr hyR)
    · have hxR : (x : ℝ) ≠ 0 := by exact_mod_cast hx0
      exact add_pos_of_pos_of_nonneg (abs_pos.mpr hxR) (abs_nonneg _)
  have hSbound : S ≤ 2 * (B : ℝ) := by dsimp [S]; linarith
  by_contra hcon
  have hgt : C * Real.log B < (L : ℝ) := not_le.mp hcon
  have h8 : (8 : ℝ) ≤ (8 / Real.log 2) * Real.log B := by
    have hm := mul_le_mul_of_nonneg_left hlog (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 8) h2))
    simpa only [div_mul_cancel₀ _ h2.ne'] using hm
  have hKL : K * Real.log B + 8 < (L : ℝ) := by dsimp [C] at hgt; nlinarith
  have hL8 : 8 ≤ L := by
    have : (8 : ℝ) < L := by nlinarith [mul_pos hK hlogpos]
    exact_mod_cast (le_of_lt this)
  let N := L - 8
  have hNL : N + 7 < L := by dsimp [N]; omega
  have hNcast : (N : ℝ) = (L : ℝ) - 8 := by dsimp [N]; rw [Nat.cast_sub hL8]; norm_num
  have hNK : K * Real.log B ≤ (N : ℝ) := by rw [hNcast]; linarith
  let A := α / (B : ℝ)
  let D := 3 * (B : ℝ) ^ 2 / α
  have hA : 0 < A := div_pos hα hBpos
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hPlower (n : ℕ) (hn : N ≤ n) : A * φ ^ n ≤ |(gibonacciNumber x y n : ℝ)| := by
    have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hth : c₁ * (Real.log S + 1) ≤ (n : ℝ) := calc
      _ ≤ c₁ * (Real.log (2 * (B : ℝ)) + 1) :=
        mul_le_mul_of_nonneg_left (add_le_add (Real.log_le_log hS hSbound) le_rfl) hc₁.le
      _ = c₁ * (Real.log 2 + 1) + c₁ * Real.log B := by
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hBpos.ne']; ring
      _ ≤ k₀ * Real.log B := hthreshold B hB
      _ ≤ K * Real.log B := mul_le_mul_of_nonneg_right (le_max_left _ _) hlogpos.le
      _ ≤ n := hNK.trans hnR
    have hp := hP x y hxy n hth
    have hnum : 0 < c₀ * φ ^ (n + 1) := mul_pos hc₀ (pow_pos hφ _)
    calc A * φ ^ n = c₀ * φ ^ (n + 1) / (2 * (B : ℝ)) := by
          dsimp [A, α]; rw [pow_succ]; ring
      _ ≤ c₀ * φ ^ (n + 1) / S := div_le_div_of_nonneg_left hnum.le hS hSbound
      _ ≤ _ := hp
  have hgrowth (n : ℕ) (hn : N ≤ n) (hnL : n < L) :
      A * φ ^ n ≤ |(gibonacciNumber x y n : ℝ)| ∧
        |((generalizedTribonacci a b c n / gibonacciNumber x y n : ℤ) : ℝ)| ≤ D * r ^ n := by
    refine ⟨hPlower n hn, ?_⟩
    let R : ℤ := generalizedTribonacci a b c n / gibonacciNumber x y n
    have hR : generalizedTribonacci a b c n = gibonacciNumber x y n * R :=
      (Int.mul_ediv_cancel' (hrun n hnL).2).symm
    apply (mul_le_mul_iff_left₀ (mul_pos hA (pow_pos hφ n))).mp
    calc |(R : ℝ)| * (A * φ ^ n) ≤ |(R : ℝ)| * |(gibonacciNumber x y n : ℝ)| :=
          mul_le_mul_of_nonneg_left (hPlower n hn) (abs_nonneg _)
      _ = |(generalizedTribonacci a b c n : ℝ)| := by
          rw [mul_comm, ← abs_mul, ← Int.cast_mul, ← hR]
      _ ≤ (|(a : ℝ)| + |(b : ℝ)| + |(c : ℝ)|) * (2 : ℝ) ^ n := tribonacci_upper a b c n
      _ ≤ 3 * (B : ℝ) * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) n)
      _ = D * r ^ n * (A * φ ^ n) := by
          dsimp [D, r, A]
          rw [div_pow]
          field_simp [hα.ne', hBpos.ne', (pow_pos hφ n).ne']
  have hy0 : y ≠ 0 := (hrun 1 (by omega)).1
  have hgB : |((Int.gcd x y : ℕ) : ℝ)| ≤ (B : ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hg := Int.gcd_le_natAbs_right x hy0
    have hgR : ((Int.gcd x y : ℕ) : ℝ) ≤ (y.natAbs : ℝ) := by exact_mod_cast hg
    have he : (y.natAbs : ℝ) = |(y : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [he] at hgR
    exact hgR.trans hyabs
  have hsmall (n : ℕ) (hn : N ≤ n) (_hnL : n + 3 < L) :
      |((Int.gcd x y : ℕ) : ℝ)| * (4 * (D * r ^ (n + 2))) < A * φ ^ n := by
    have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hkn : k₁ * Real.log B ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogpos.le).trans (hNK.trans hnR)
    have hsmall := hgeometric B hB n hkn
    have hpowpos : 0 < A * φ ^ n := mul_pos hA (pow_pos hφ n)
    calc |((Int.gcd x y : ℕ) : ℝ)| * (4 * (D * r ^ (n + 2)))
          ≤ (B : ℝ) * (4 * (D * r ^ (n + 2))) :=
            mul_le_mul_of_nonneg_right hgB (by positivity)
      _ = (M * (B : ℝ) ^ 4 * s ^ n) * (A * φ ^ n) := by
          dsimp [M, s, D, A, r]
          simp only [pow_add, div_pow]
          field_simp [hα.ne', hBpos.ne', (pow_pos hφ n).ne']
          ring
      _ < 1 * (A * φ ^ n) := mul_lt_mul_of_pos_right hsmall hpowpos
      _ = _ := one_mul _
  exact finite_run_impossible x y a b c L N hrun hNL habc A D r hA hD hr hgrowth hsmall

end

end MetaMathlibExt
