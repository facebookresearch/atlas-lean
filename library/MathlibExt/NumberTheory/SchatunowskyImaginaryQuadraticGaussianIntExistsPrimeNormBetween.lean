/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Data.Nat.Nth
public import MathlibExt.NumberTheory.Schatunowsky
public import MathlibExt.NumberTheory.SchatunowskyGaussian
public import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadratic
public import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadraticExistsQuadPrimeNormPowLtQuadPrimorialNorm

import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.CentralBinomLog
import MathlibExt.NumberTheory.PrimeInterval.Breusch.Theta

/-!
# Bertrand's postulate for Gaussian integers

* `MetaMathlibExt.gaussianInt_exists_prime_norm_between` gives a Gaussian prime of norm in
  `(N, 2 * N]` above any Gaussian prime of norm `N ≠ 2`.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open Finset ArithmeticFunction
open MathlibExt.NumberTheory.BreuschWanted.Internal (log_le_sqrt06)

private def character (n : ℕ) : ℝ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

private lemma character_mul (a b : ℕ) : character (a * b) = character a * character b := by
  simp only [character, Nat.mul_mod a b]
  have ha := Nat.mod_lt a (by decide : 0 < 4)
  have hb := Nat.mod_lt b (by decide : 0 < 4)
  interval_cases a % 4 <;> interval_cases b % 4 <;> norm_num

private def characterSum (q : ℕ) : ℤ :=
  if q % 4 = 1 ∨ q % 4 = 2 then 1 else 0

private lemma sum_character (n : ℕ) :
    ∑ i ∈ Ioc 0 n, character i = (characterSum n : ℝ) := by
  induction n with
  | zero => norm_num [characterSum]
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), ih]
    simp only [character, characterSum]
    split_ifs <;> first | omega | norm_num

private noncomputable def characterLog (n : ℕ) : ℝ :=
  ∑ i ∈ Ioc 0 n, character i * Real.log i

private lemma characterLog_bounds (n : ℕ) :
    (if characterSum n = 1 then 0 else -Real.log n) ≤ characterLog n ∧
      characterLog n ≤ (if characterSum n = 1 then Real.log n else 0) := by
  induction n with
  | zero => norm_num [characterLog, characterSum]
  | succ n ih =>
    rw [characterLog, sum_Ioc_succ_top (Nat.zero_le _), ← characterLog]
    have hlog : Real.log n ≤ Real.log (n + 1 : ℕ) := by
      rcases n with _ | n
      · simp
      · apply Real.log_le_log (by positivity)
        exact_mod_cast Nat.le_succ _
    have h0 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    simp only [characterSum, character] at ih ⊢
    split_ifs at ih ⊢ <;> first | omega | (norm_num at *; constructor <;> linarith)

private lemma characterLog_abs (n : ℕ) : |characterLog n| ≤ Real.log n := by
  have h := characterLog_bounds n
  have h0 := Real.log_natCast_nonneg n
  rw [abs_le]
  split_ifs at h <;> constructor <;> linarith

private def unitWeight (n : ℕ) : ℝ := if n = 0 then 0 else 1

private lemma unitWeight_mul (a b : ℕ) : unitWeight (a * b) = unitWeight a * unitWeight b := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [unitWeight, mul_eq_zero, ha, hb]

private lemma unitWeight_of_mem {n i : ℕ} (hi : i ∈ Ioc 0 n) : unitWeight i = 1 := by
  simp [unitWeight, (mem_Ioc.mp hi).1.ne']

private lemma sum_unitWeight (n : ℕ) : ∑ i ∈ Ioc 0 n, unitWeight i = (n : ℝ) := by
  rw [sum_congr rfl (fun _ hi => unitWeight_of_mem hi)]
  simp

private lemma scaled_convolution (w : ℕ → ℝ) (hw : w 0 = 0)
    (hmul : ∀ a b, w (a * b) = w a * w b) (N k : ℕ) :
    ∑ i ∈ Ioc 0 (N / k), w i * Real.log i =
      ∑ d ∈ Ioc 0 N, w d * Λ d * ∑ i ∈ Ioc 0 (N / d / k), w i := by
  let f : ArithmeticFunction ℝ := ⟨fun d => w d * Λ d, by simp⟩
  let g : ArithmeticFunction ℝ := ⟨w, hw⟩
  have term (n : ℕ) : (f * g) n = w n * Real.log n := by
    rw [ArithmeticFunction.mul_apply, ← ArithmeticFunction.vonMangoldt_sum,
      ← Nat.sum_divisorsAntidiagonal (fun i _ => Λ i), Finset.mul_sum]
    refine sum_congr rfl fun ⟨a, b⟩ hab => ?_
    change w a * Λ a * w b = w n * Λ a
    rw [← (Nat.mem_divisorsAntidiagonal.mp hab).1, hmul]
    ring
  have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum f g (N / k)
  simp only [term, f, g, ArithmeticFunction.coe_mk] at h
  rw [h]
  have hdiv (d : ℕ) : N / k / d = N / d / k := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm k d]
  simp_rw [← hdiv]
  apply sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self _ _))
  intro d hd hout
  have hlt : N / k < d := lt_of_not_ge fun hle => hout (mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1, hle⟩)
  simp [Nat.div_eq_of_lt hlt]

private lemma factorial_convolution (N k : ℕ) :
    Real.log (N / k).factorial = ∑ d ∈ Ioc 0 N, Λ d * (N / d / k : ℕ) := by
  have h := scaled_convolution unitWeight (by simp [unitWeight]) unitWeight_mul N k
  simp_rw [sum_unitWeight] at h
  rw [← Real.sum_log_eq_log_factorial]
  calc
    _ = ∑ i ∈ Ioc 0 (N / k), unitWeight i * Real.log i :=
      sum_congr rfl fun i hi => by rw [unitWeight_of_mem hi, one_mul]
    _ = _ := h
    _ = _ := sum_congr rfl fun d hd => by rw [unitWeight_of_mem hd, one_mul]

private lemma character_convolution (N k : ℕ) :
    characterLog (N / k) =
      ∑ d ∈ Ioc 0 N, character d * Λ d * (characterSum (N / d / k) : ℝ) := by
  simpa only [characterLog, sum_character] using
    scaled_convolution character (by norm_num [character]) character_mul N k

-- The ordinary kernel comes from two central binomial coefficients, at scales 1 and 1/3.
-- At quotient 1 the character kernel selects primes in the residue class 1 modulo 4, apart from 2.
private def ordinaryKernel (q : ℕ) : ℤ := ((q % 2 : ℕ) : ℤ) - (((q / 3) % 2 : ℕ) : ℤ)

private def characterKernel (q : ℕ) : ℤ :=
  characterSum q - characterSum (q / 2) + characterSum (q / 3) - characterSum (q / 5)

private noncomputable def coefficient (q d : ℕ) : ℝ :=
  (ordinaryKernel q : ℝ) + character d * (characterKernel q : ℝ)

private lemma coefficient_le (q d : ℕ) (b : ℤ)
    (hplus : ordinaryKernel q + characterKernel q ≤ b)
    (hminus : ordinaryKernel q - characterKernel q ≤ b) (h₀ : ordinaryKernel q ≤ b) :
    coefficient q d ≤ b := by
  have hplus' : (ordinaryKernel q : ℝ) + (characterKernel q : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast hplus
  have hminus' : (ordinaryKernel q : ℝ) - (characterKernel q : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast hminus
  have h₀' : (ordinaryKernel q : ℝ) ≤ (b : ℝ) := by exact_mod_cast h₀
  unfold coefficient character
  split_ifs <;> linarith

private lemma coefficient_bound (q d : ℕ) : coefficient q d ≤ 3 := by
  have h (i : ℕ) : 0 ≤ characterSum i ∧ characterSum i ≤ 1 := by
    unfold characterSum
    split_ifs <;> decide
  have ho : ordinaryKernel q ≤ 1 := by
    unfold ordinaryKernel
    omega
  exact_mod_cast (coefficient_le q d 3 (by unfold characterKernel; linarith
    [(h q).2, (h (q / 2)).1, (h (q / 3)).2, (h (q / 5)).1])
    (by unfold characterKernel; linarith
      [(h q).1, (h (q / 2)).2, (h (q / 3)).1, (h (q / 5)).2]) (by omega))

-- Away from quotient 1 the first two positive levels begin at 6 and 11.
private lemma coefficient_small (q d : ℕ) (hq : q < 32) :
    coefficient q d ≤ (if 6 ≤ q then 1 else 0) + (if 11 ≤ q then 1 else 0) +
      (if q = 1 then 2 else 0) := by
  have h : ∀ i : Fin 32, let q := i.val
      let b : ℤ := (if 6 ≤ q then 1 else 0) + (if 11 ≤ q then 1 else 0) +
        (if q = 1 then 2 else 0)
      ordinaryKernel q + characterKernel q ≤ b ∧ ordinaryKernel q - characterKernel q ≤ b ∧
        ordinaryKernel q ≤ b := by decide
  obtain ⟨h₁, h₂, h₃⟩ := h ⟨q, hq⟩
  have hb := coefficient_le q d _ h₁ h₂ h₃
  push_cast at hb
  split_ifs at hb ⊢ <;> simpa using hb

private lemma ordinaryKernel_real (q : ℕ) :
    (ordinaryKernel q : ℝ) = (q : ℝ) - 2 * (q / 2 : ℕ) - (q / 3 : ℕ) + 2 * (q / 6 : ℕ) := by
  have h₁ : (↑(q % 2) : ℝ) + 2 * (q / 2 : ℕ) = q := by
    exact_mod_cast (show q % 2 + 2 * (q / 2) = q by omega)
  have h₂ : (↑(q / 3 % 2) : ℝ) + 2 * (q / 6 : ℕ) = (q / 3 : ℕ) := by
    exact_mod_cast (show q / 3 % 2 + 2 * (q / 6) = q / 3 by omega)
  simp only [ordinaryKernel, Int.cast_sub, Int.cast_natCast]
  linarith only [h₁, h₂]

private lemma coefficient_sum (m : ℕ) :
    ∑ d ∈ Ioc 0 (12 * m), coefficient (12 * m / d) d * Λ d =
      Real.log (6 * m).centralBinom - Real.log (2 * m).centralBinom +
      characterLog (12 * m) - characterLog (6 * m) + characterLog (4 * m) -
      characterLog (12 * m / 5) := by
  simp only [coefficient, ordinaryKernel_real, characterKernel, Int.cast_add, Int.cast_sub,
    add_mul, sub_mul, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, log_centralBinom]
  have hf (k : ℕ) :
      ∑ d ∈ Ioc 0 (12 * m), ((12 * m / d / k : ℕ) : ℝ) * Λ d =
        Real.log (12 * m / k).factorial := by
    rw [factorial_convolution]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hf' (k : ℕ) :
      ∑ d ∈ Ioc 0 (12 * m), (2 * (12 * m / d / k : ℕ) : ℝ) * Λ d =
        2 * Real.log (12 * m / k).factorial := by
    simp_rw [mul_assoc, ← mul_sum, hf]
  have hc (k : ℕ) :
      ∑ d ∈ Ioc 0 (12 * m), character d * (characterSum (12 * m / d / k) : ℝ) * Λ d =
        characterLog (12 * m / k) := by
    rw [character_convolution]
    exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
  have h₁ := hf 1
  have h₂ := hc 1
  simp only [Nat.div_one] at h₁ h₂
  rw [h₁, hf' 2, hf 3, hf' 6, h₂, hc 2, hc 3, hc 5]
  simp only [show 12 * m / 2 = 6 * m by omega, show 12 * m / 3 = 4 * m by omega,
    show 12 * m / 6 = 2 * m by omega, ← Nat.mul_assoc]
  ring

private lemma log_nat_mono {a b : ℕ} (h : a ≤ b) :
    Real.log (a : ℝ) ≤ Real.log (b : ℝ) := by
  by_cases ha : a = 0
  · simpa [ha] using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast h)

private lemma coefficient_sum_lower (m : ℕ) :
    8 * (m : ℝ) * Real.log 2 - 5 * Real.log (12 * m + 1 : ℕ) ≤
      ∑ d ∈ Ioc 0 (12 * m), coefficient (12 * m / d) d * Λ d := by
  rw [coefficient_sum]
  have hl := Nat.four_pow_le_two_mul_add_one_mul_centralBinom (6 * m)
  have hu := Nat.centralBinom_le_four_pow (2 * m)
  have hlr := Real.log_le_log (show (0 : ℝ) < (4 : ℝ) ^ (6 * m) by positivity)
    (show (4 : ℝ) ^ (6 * m) ≤ ↑((2 * (6 * m) + 1) * (6 * m).centralBinom) by
      exact_mod_cast hl)
  have hur := Real.log_le_log (show (0 : ℝ) < (↑(2 * m).centralBinom : ℝ) by
      exact_mod_cast Nat.centralBinom_pos (2 * m))
    (show (↑(2 * m).centralBinom : ℝ) ≤ (4 : ℝ) ^ (2 * m) by exact_mod_cast hu)
  push_cast at hlr hur
  rw [Real.log_pow, Real.log_mul (by positivity)
    (by exact_mod_cast (Nat.centralBinom_pos (6 * m)).ne')] at hlr
  rw [Real.log_pow] at hur
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h4] at hlr hur
  have hc (k : ℕ) (hk : k ≤ 12 * m + 1) :
      -Real.log (12 * m + 1 : ℕ) ≤ characterLog k ∧
        characterLog k ≤ Real.log (12 * m + 1 : ℕ) :=
    abs_le.mp ((characterLog_abs k).trans (log_nat_mono hk))
  have h₁ := (hc (12 * m) (by omega)).1
  have h₂ := (hc (6 * m) (by omega)).2
  have h₃ := (hc (4 * m) (by omega)).1
  have h₄ := (hc (12 * m / 5) (by omega)).2
  push_cast at h₁ h₂ h₃ h₄ hlr hur ⊢
  have he : (2 : ℝ) * (6 * m) + 1 = 12 * m + 1 := by ring
  rw [he] at hlr
  linarith only [hlr, hur, h₁, h₂, h₃, h₄]

private lemma coefficient_at_one {d : ℕ} (hd : d % 4 ≠ 1) (ho : d % 2 = 1) :
    coefficient 1 d ≤ 0 := by
  have h : d % 4 = 3 := by omega
  norm_num [coefficient, ordinaryKernel, characterKernel, characterSum, character, hd, h]

private lemma sum_prime_cutoff (N k : ℕ) :
    ∑ d ∈ Ioc 0 N, (if d.Prime ∧ d ≤ N / k then Real.log (d : ℝ) else 0) =
      Chebyshev.theta (N / k : ℕ) := by
  rw [← sum_filter, Chebyshev.theta, Nat.floor_natCast]
  congr 1
  ext d
  simp only [mem_filter, mem_Ioc]
  have hle := Nat.div_le_self N k
  constructor
  · rintro ⟨⟨hd, _⟩, hp, hk⟩
    exact ⟨⟨hd, hk⟩, hp⟩
  · rintro ⟨⟨hd, hk⟩, hp⟩
    exact ⟨⟨hd, hk.trans hle⟩, hp, hk⟩

private lemma coefficient_sum_upper (N x : ℕ) (hlo : N / 2 ≤ x) (hhi : x ≤ N / 2 + 5)
    (hN : N ≤ 2 * x) (hlarge : 4 ≤ N)
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ x < p ∧ p ≤ 2 * x) :
    ∑ d ∈ Ioc 0 N, coefficient (N / d) d * Λ d ≤
      Chebyshev.theta (N / 6 : ℕ) + Chebyshev.theta (N / 11 : ℕ) +
      Chebyshev.theta (N / 32 : ℕ) +
      3 * (Chebyshev.psi N - Chebyshev.theta N) + 10 * Real.log N := by
  classical
  let cutoff (k d : ℕ) := if d.Prime ∧ d ≤ N / k then Real.log (d : ℝ) else 0
  let powers (d : ℕ) := if ¬d.Prime then Λ d else 0
  let edge (d : ℕ) := if d ∈ Ioc (N / 2) x then Real.log (N : ℝ) else 0
  have hpoint (d : ℕ) (hd : d ∈ Ioc 0 N) :
      coefficient (N / d) d * Λ d ≤
        cutoff 6 d + cutoff 11 d + cutoff 32 d + 3 * powers d + 2 * edge d := by
    have hd0 := (mem_Ioc.mp hd).1
    have hdN := (mem_Ioc.mp hd).2
    have hlog := Real.log_natCast_nonneg d
    have hlogN := Real.log_natCast_nonneg N
    have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
    have hcut (k : ℕ) (hk : 0 < k) : k ≤ N / d ↔ d ≤ N / k := by
      rw [Nat.le_div_iff_mul_le hd0, Nat.le_div_iff_mul_le hk, Nat.mul_comm k d]
    by_cases hp : d.Prime
    · simp only [cutoff, powers, hp, true_and, not_true_eq_false, ite_false, mul_zero, add_zero,
        ← hcut 6 (by decide), ← hcut 11 (by decide), ← hcut 32 (by decide),
        vonMangoldt_apply_prime hp]
      by_cases hq : 32 ≤ N / d
      · have h₆ : 6 ≤ N / d := by omega
        have h₁₁ : 11 ≤ N / d := by omega
        simp only [hq, h₆, h₁₁, ite_true]
        have hb := mul_le_mul_of_nonneg_right (coefficient_bound (N / d) d) hlog
        unfold edge
        split_ifs <;> linarith
      by_cases h₁ : N / d = 1
      · norm_num [h₁]
        by_cases hm : d % 4 = 1
        · have hdx : d ≤ x := by
            by_contra hh
            exact hno ⟨d, hp, hm, by omega, hdN.trans hN⟩
          have hdlo : N / 2 < d := by
            apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
            exact (Nat.div_lt_iff_lt_mul hd0).1 (by omega : N / d < 2)
              |>.trans_le (by rw [Nat.mul_comm])
          have hb := mul_le_mul_of_nonneg_right
            (show coefficient 1 d ≤ 2 by norm_num [coefficient, ordinaryKernel,
              characterKernel, characterSum, character, hm]) hlog
          have he : d ∈ Ioc (N / 2) x := mem_Ioc.mpr ⟨hdlo, hdx⟩
          simp only [edge, he, ite_true]
          linarith [log_nat_mono hdN]
        · have ho : d % 2 = 1 := by
            rcases hp.eq_two_or_odd with rfl | hdOdd
            · omega
            · omega
          have hb := mul_nonpos_of_nonpos_of_nonneg (coefficient_at_one hm ho) hlog
          unfold edge
          split_ifs <;> linarith
      · have hb := coefficient_small (N / d) d (by omega)
        simp only [h₁, hq, ite_false, add_zero] at hb ⊢
        have hm := mul_le_mul_of_nonneg_right hb hlog
        unfold edge
        split_ifs at hm ⊢ <;> simp_all <;> linarith
    · simp only [cutoff, powers, hp, false_and, ite_false, not_false_eq_true, ite_true, zero_add]
      have hb := mul_le_mul_of_nonneg_right (coefficient_bound (N / d) d) hΛ
      unfold edge
      split_ifs <;> linarith
  have hs := sum_le_sum hpoint
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum] at hs
  have hpows := Chebyshev.psi_sub_theta_eq_sum_not_prime (N : ℝ)
  rw [Nat.floor_natCast, sum_filter] at hpows
  change Chebyshev.psi N - Chebyshev.theta N = ∑ d ∈ Ioc 0 N, powers d at hpows
  simp only [cutoff, sum_prime_cutoff, ← hpows] at hs
  have hedge : ∑ d ∈ Ioc 0 N, edge d ≤ 5 * Real.log N := by
    change ∑ d ∈ Ioc 0 N, (if d ∈ Ioc (N / 2) x then Real.log (N : ℝ) else 0) ≤ _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hsub : (Ioc 0 N).filter (· ∈ Ioc (N / 2) x) ⊆ Ioc (N / 2) x :=
      fun _ hd => (mem_filter.mp hd).2
    have hcard := card_le_card hsub
    rw [Nat.card_Ioc] at hcard
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show _ ≤ 5 by omega))
      (Real.log_natCast_nonneg N)
  linarith only [hs, hedge]

private lemma theta_bound_cutoff (N k : ℕ) (hk : 0 < k) :
    Chebyshev.theta (N / k : ℕ) ≤ Real.log 4 * (N : ℝ) / k := by
  have h : (↑(N / k) : ℝ) ≤ (N : ℝ) / k := by
    rw [le_div_iff₀ (by exact_mod_cast hk)]
    exact_mod_cast Nat.div_mul_le_self N k
  calc
    _ ≤ Real.log 4 * (↑(N / k) : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ _ := by rw [mul_div_assoc]; gcongr

private lemma large_interval (x : ℕ) (hx : 10000000 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ x < p ∧ p ≤ 2 * x := by
  by_contra hno
  let m := x / 6
  have hN : (10 ^ 7 : ℝ) ≤ (12 * m : ℕ) := by
    exact_mod_cast (show 10 ^ 7 ≤ 12 * m by dsimp [m]; omega)
  have hN1 : (1 : ℝ) ≤ (12 * m : ℕ) := by linarith
  have hupper := coefficient_sum_upper (12 * m) x (by dsimp [m]; omega)
    (by dsimp [m]; omega) (by dsimp [m]; omega) (by dsimp [m]; omega) hno
  have hlower := coefficient_sum_lower m
  have ht₆ := theta_bound_cutoff (12 * m) 6 (by decide)
  have ht₁₁ := theta_bound_cutoff (12 * m) 11 (by decide)
  have ht₃₂ := theta_bound_cutoff (12 * m) 32 (by decide)
  have he := Chebyshev.psi_sub_theta_le hN1
  have hlog := log_le_sqrt06 (12 * m : ℕ) hN
  have hlog' := log_le_sqrt06 (12 * m + 1 : ℕ) (by push_cast; push_cast at hN; linarith)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ (12 * m : ℕ) by positivity)
  have hs : 100 ≤ Real.sqrt (12 * m : ℕ) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    linarith
  have hs' : 100 ≤ Real.sqrt (12 * m + 1 : ℕ) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    push_cast at hN ⊢
    linarith
  have hl : Real.log (12 * m : ℕ) ≤ 0.00006 * (12 * m : ℕ) := by
    nlinarith only [hlog, hsq, mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (12 * m : ℕ))]
  have hl' : Real.log (12 * m + 1 : ℕ) ≤ 0.00006 * (12 * m + 1 : ℕ) := by
    have hsq' := Real.sq_sqrt (show (0 : ℝ) ≤ (12 * m + 1 : ℕ) by positivity)
    nlinarith only [hlog', hsq', mul_le_mul_of_nonneg_right hs'
      (Real.sqrt_nonneg (12 * m + 1 : ℕ))]
  have herr : Chebyshev.psi (12 * m : ℕ) - Chebyshev.theta (12 * m : ℕ) ≤
      0.012 * (12 * m : ℕ) := by
    nlinarith only [he, hsq, mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg (12 * m : ℕ))]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h4] at ht₆ ht₁₁ ht₃₂
  have hmain := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (show (0 : ℝ) ≤ m by positivity)
  push_cast at hupper hlower ht₆ ht₁₁ ht₃₂ hl hl' herr hN
  linarith only [hupper, hlower, ht₆, ht₁₁, ht₃₂, hl, hl', herr, hN, hmain]

private def primeChain (lo limit : ℕ) : List ℕ → Prop
  | [] => limit ≤ lo
  | p :: ps => p.Prime ∧ p % 4 = 1 ∧ lo < p ∧ p ≤ 2 * lo ∧ primeChain p limit ps

private lemma primeChain_sound {lo limit x : ℕ} {ps : List ℕ}
    (hc : primeChain lo limit ps) (hlo : lo ≤ x) (hhi : x < limit) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ x < p ∧ p ≤ 2 * x := by
  induction ps generalizing lo with
  | nil => simp only [primeChain] at hc; omega
  | cons p ps ih =>
    obtain ⟨hp, hm, _, hle, hc'⟩ := hc
    by_cases hxp : x < p
    · exact ⟨p, hp, hm, hxp, by omega⟩
    · exact ih hc' (by omega)

private lemma prime_interval (x : ℕ) (hx : 7 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ x < p ∧ p ≤ 2 * x := by
  by_cases h : 10000000 ≤ x
  · exact large_interval x h
  · apply primeChain_sound (lo := 7) (limit := 10000000)
      (ps := [13, 17, 29, 53, 101, 197, 389, 773, 1493, 2969, 5897, 11789, 23561,
        47093, 94169, 188333, 376657, 753257, 1506509, 3012949, 6025889, 12051769])
      _ hx (by omega)
    norm_num [primeChain]

private lemma gaussian_prime_of_prime_norm {z : GaussianInt} (hz : Nat.Prime z.norm.natAbs) :
    Prime z := by
  refine irreducible_iff_prime.mp ⟨fun hu => hz.one_lt.ne' (Zsqrtd.norm_eq_one_iff.mpr hu), ?_⟩
  intro a b hab
  have h : Nat.Prime (a.norm.natAbs * b.norm.natAbs) := by
    simpa only [hab, Zsqrtd.norm_mul, Int.natAbs_mul] using hz
  rcases Nat.prime_mul_iff.mp h with ⟨_, hb⟩ | ⟨_, ha⟩
  · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb)
  · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)

private lemma gaussian_of_split_prime {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1) :
    ∃ ρ : GaussianInt, Prime ρ ∧ ρ.norm = p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hab' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p := by exact_mod_cast hab
  have hn : (⟨a, b⟩ : GaussianInt).norm = p := by
    rw [Zsqrtd.norm_def]
    simp
    nlinarith
  exact ⟨⟨a, b⟩, gaussian_prime_of_prime_norm (by rw [hn]; simpa using hp), hn⟩

end Helpers

/-- **Bertrand's postulate for Gaussian integers.** Let $N(a + bi) = a^2 + b^2$ be the norm on the
Gaussian integers $\mathbb{Z}[i]$. For every prime element $\pi$ of $\mathbb{Z}[i]$ with
$N(\pi) \ne 2$ (that is, $\pi$ is not an associate of $1 + i$) there is a prime element $\rho$
of $\mathbb{Z}[i]$ with $N(\pi) < N(\rho) \le 2N(\pi)$.

Source: Hirofumi Nakai, Ken Sasaki and Konoka Yoshida, *Schatunowsky-type Theorems for Imaginary
Quadratic Integer Rings of Class Number One*, INTEGERS 26 (2026), Article A110, Lemma 2
(`integers-2026-A110-lem-2`). -/
public theorem gaussianInt_exists_prime_norm_between {π : GaussianInt} (hπ : Prime π)
    (hπ₂ : π.norm ≠ 2) :
    ∃ ρ : GaussianInt, Prime ρ ∧ π.norm < ρ.norm ∧ ρ.norm ≤ 2 * π.norm
    := by
  have h₀ : π.norm ≠ 0 := fun h => hπ.ne_zero (GaussianInt.norm_eq_zero.mp h)
  have h₁ : π.norm ≠ 1 := fun h =>
    hπ.not_isUnit ((Zsqrtd.norm_eq_one_iff' (by norm_num) π).mp h)
  have hn := GaussianInt.norm_nonneg π
  by_cases hsmall : π.norm < 5
  · obtain ⟨ρ, hp, hρ⟩ := gaussian_of_split_prime (p := 5) (by decide) (by decide)
    exact ⟨ρ, hp, by omega, by omega⟩
  by_cases hmid : π.norm < 7
  · let : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hp := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by decide)
    have hρ : (↑(3 : ℕ) : GaussianInt).norm = 9 := by norm_num [Zsqrtd.norm_def]
    exact ⟨3, hp, by change π.norm < (↑(3 : ℕ) : GaussianInt).norm; omega,
      by change (↑(3 : ℕ) : GaussianInt).norm ≤ 2 * π.norm; omega⟩
  obtain ⟨p, hp, hm, hlo, hhi⟩ := prime_interval π.norm.toNat (by omega)
  obtain ⟨ρ, hprime, hρ⟩ := gaussian_of_split_prime hp hm
  exact ⟨ρ, hprime, by omega, by omega⟩

end

end MetaMathlibExt
