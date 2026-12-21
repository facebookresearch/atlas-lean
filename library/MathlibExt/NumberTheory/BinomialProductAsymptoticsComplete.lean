/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Multinomial
public import MathlibExt.NumberTheory.BinomialProductAsymptoticsTendstoProdMultinomialDiv
public import MathlibExt.NumberTheory.CentralBinomialProductAsymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotics of products of binomial coefficients

Proves the remaining four statements from Bernd C. Kellner, *Asymptotic Products of Binomial and
Multinomial Coefficients Revisited*, INTEGERS 24 (2024), Article A59:

* `factorialProductConstant_strictAnti_tendsto_one` (Corollary 2): `k ↦ F_{k+1}` is strictly
  decreasing and `F_k → 1` as `k → ∞`.
* `factorialProductConstant_ratio_mem_Ico` (Lemma 4): for `1 ≤ b < a`,
  `F_2 / F_1^2 ≤ F_a / (F_b * F_{a - b}) < 1`.
* `tendsto_prod_choose_div` (Theorem 6): for `1 ≤ b < a`,
  `(∏ n ∈ Icc 1 m, (a * n).choose (b * n)) / P_{a, b}(m)` tends to
  `(F_a / (F_b * F_{a - b})) * (2π)^(-1/4)` together with the constant bounds.
* `tendsto_binomialProduct_limit_row` (Theorem 11): for `n : ℕ` and `0 < x`, the `a → ∞`
  limits of the constant, the rescaled product `a^(-n(n+1)/2) ∏_{ν=1}^n (aν).choose ν`, and
  the rescaled comparison function `a^(-x(x+1)/2) P_{a,1}(x)`.
-/

set_option autoImplicit false

namespace MetaMathlibExt

open Filter Topology LogFactorialExpansion

@[expose] public section

private theorem stirlingRemainder_eq (n : ℕ) (hn : 0 < n) :
    stirlingRemainder n = Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac := log_factorial_stirlingRemainder n hn
  have hseq : Stirling.stirlingSeq n =
      (n.factorial : ℝ) / (Real.sqrt (2 * n) * ((n : ℝ) / Real.exp 1) ^ n) := rfl
  rw [hseq, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_mul (by norm_num) hn0.ne', Real.log_pow,
    Real.log_div hn0.ne' (by positivity), Real.log_exp, Real.log_sqrt (by positivity)]
  rw [Real.log_mul (by positivity) hn0.ne',
    Real.log_mul (by norm_num) Real.pi_pos.ne'] at hfac
  linarith

private theorem stirlingRemainder_limit_aux : Tendsto stirlingRemainder atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ =>
      Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi)) atTop (𝓝 0) := by
    simpa only [sub_self] using
      ((Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).sub_const
        (Real.log (Real.sqrt Real.pi)))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (stirlingRemainder_eq n hn).symm

private theorem stirlingRemainder_lower_cube_step (n : ℕ) (hn : 0 < n) :
    (1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3)) -
        (1 / (12 * ((n : ℝ) + 1)) - 1 / (360 * ((n : ℝ) + 1) ^ 3)) ≤
      stirlingRemainder n - stirlingRemainder (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hsum := Stirling.log_stirlingSeq_sdiff_hasSum m
  have h2 := sum_le_hasSum ({0, 1} : Finset ℕ) (fun j _ => by positivity) hsum
  simp only [Finset.sum_pair (show (0 : ℕ) ≠ 1 by decide), Nat.cast_one,
    zero_add, pow_one] at h2
  rw [stirlingRemainder_eq (m + 1) (by omega), stirlingRemainder_eq (m + 2) (by omega)]
  have hdiff :
      (Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Real.sqrt Real.pi)) -
          (Real.log (Stirling.stirlingSeq (m + 2)) - Real.log (Real.sqrt Real.pi)) =
        Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2)) := by
    ring
  rw [hdiff]
  set x : ℝ := (m : ℝ) + 1
  have hx : 0 < x := by positivity
  have hpoly :
      (1 / (12 * x) - 1 / (360 * x ^ 3)) -
          (1 / (12 * (x + 1)) - 1 / (360 * (x + 1) ^ 3)) ≤
        1 / (3 * (2 * x + 1) ^ 2) + 1 / (5 * (2 * x + 1) ^ 4) := by
    rw [sub_le_iff_le_add, ← sub_nonneg]
    have hident :
        1 / (3 * (2 * x + 1) ^ 2) + 1 / (5 * (2 * x + 1) ^ 4) +
            (1 / (12 * (x + 1)) - 1 / (360 * (x + 1) ^ 3)) -
            (1 / (12 * x) - 1 / (360 * x ^ 3)) =
          (10 * (x * (x + 1)) ^ 2 + 11 * (x * (x + 1)) + 1) /
            (360 * x ^ 3 * (x + 1) ^ 3 * (2 * x + 1) ^ 4) := by
      field_simp
      ring
    rw [hident]
    positivity
  have hstep :
      1 / (3 * (2 * x + 1) ^ 2) + 1 / (5 * (2 * x + 1) ^ 4) =
        1 / (2 * (1 : ℝ) + 1) * (1 / (2 * x + 1)) ^ 2 +
          1 / (2 * ((1 : ℝ) + 1) + 1) * ((1 / (2 * x + 1)) ^ 2) ^ 2 := by
    field_simp
    ring
  calc
    (1 / (12 * ((m + 1 : ℕ) : ℝ)) - 1 / (360 * ((m + 1 : ℕ) : ℝ) ^ 3)) -
        (1 / (12 * (((m + 1 : ℕ) : ℝ) + 1)) - 1 / (360 * (((m + 1 : ℕ) : ℝ) + 1) ^ 3))
        = (1 / (12 * x) - 1 / (360 * x ^ 3)) -
          (1 / (12 * (x + 1)) - 1 / (360 * (x + 1) ^ 3)) := by
      simp only [x, Nat.cast_add, Nat.cast_one]
    _ ≤ 1 / (3 * (2 * x + 1) ^ 2) + 1 / (5 * (2 * x + 1) ^ 4) := hpoly
    _ = 1 / (2 * (1 : ℝ) + 1) * (1 / (2 * x + 1)) ^ 2 +
          1 / (2 * ((1 : ℝ) + 1) + 1) * ((1 / (2 * x + 1)) ^ 2) ^ 2 := hstep
    _ ≤ Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2)) := by
      simpa only [x, Nat.cast_add, Nat.cast_one] using h2

private theorem stirlingRemainder_lower_cube (n : ℕ) (hn : 0 < n) :
    1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3) ≤ stirlingRemainder n := by
  have ht1 : Tendsto (fun m : ℕ => (12 * ((m : ℝ) + 1))) atTop atTop :=
    tendsto_atTop_mono (fun m => by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith) tendsto_natCast_atTop_atTop
  have ht3 : Tendsto (fun m : ℕ => (360 * ((m : ℝ) + 1) ^ 3)) atTop atTop :=
    tendsto_atTop_mono (fun m => by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [sq_nonneg ((m : ℝ) + 1)]) tendsto_natCast_atTop_atTop
  have hi1 : Tendsto (fun m : ℕ => (1 : ℝ) / (12 * ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp ht1
  have hi3 : Tendsto (fun m : ℕ => (1 : ℝ) / (360 * ((m : ℝ) + 1) ^ 3)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp ht3
  have hsr : Tendsto (fun m : ℕ => stirlingRemainder (m + 1)) atTop (𝓝 0) :=
    stirlingRemainder_limit_aux.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun m : ℕ => stirlingRemainder (m + 1) -
      (1 / (12 * ((m : ℝ) + 1)) - 1 / (360 * ((m : ℝ) + 1) ^ 3))) atTop (𝓝 0) := by
    simpa only [sub_zero] using hsr.sub (hi1.sub hi3)
  have hanti : Antitone (fun m : ℕ => stirlingRemainder (m + 1) -
      (1 / (12 * ((m : ℝ) + 1)) - 1 / (360 * ((m : ℝ) + 1) ^ 3))) := by
    apply antitone_nat_of_succ_le
    intro m
    have h := stirlingRemainder_lower_cube_step (m + 1) (by omega)
    push_cast at h ⊢
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := hanti.le_of_tendsto hlim m
  simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at h ⊢
  linarith

private theorem sum_Icc_cast_aux (n : ℕ) :
    (∑ ν ∈ Finset.Icc 1 n, (ν : ℝ)) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

private theorem sum_Icc_log_aux (n : ℕ) :
    (∑ ν ∈ Finset.Icc 1 n, Real.log (ν : ℝ)) = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), add_comm]

private theorem sum_stirlingRemainder_limit_aux (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (∑ ν ∈ Finset.Icc 1 n, stirlingRemainder (k * ν)) -
        Real.log n / (12 * k)) atTop (𝓝 (Real.log (factorialProductConstant k))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hbase := (tendsto_prod_factorial_mul_div k hk).log (factorialProductConstant_pos k).ne'
  have hi : Tendsto (fun n : ℕ => 1 / (24 * (n : ℝ))) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (24 * (n : ℝ))) atTop atTop :=
      tendsto_atTop_mono (fun n => by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith) tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp ht
  have h := (((hbase.sub (error_limits.2.const_mul (k : ℝ))).sub
    (factorialError_limit.div_const 2)).sub hi)
  simp only [mul_zero, zero_div, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hprod_pos : 0 < ∏ ν ∈ Finset.Icc 1 n, ((k * ν).factorial : ℝ) :=
    Finset.prod_pos (fun _ _ => by positivity)
  have hA : 0 < glaisherKinkelinConstant := glaisherKinkelinConstant_pos
  have hden_pos : 0 < glaisherKinkelinConstant ^ k * (2 * Real.pi) ^ ((1 : ℝ) / 4) *
      ((k : ℝ) * Real.exp (-3 / 2) * n) ^ ((k : ℝ) * ((n : ℝ) * (n + 1) / 2)) *
      (2 * Real.pi * k * Real.exp ((k : ℝ) / 2 - 1) * n) ^ ((n : ℝ) / 2) *
      (n : ℝ) ^ (((k : ℝ) ^ 2 + 3 * k + 1) / (12 * k)) := by
    positivity
  rw [Real.log_div hprod_pos.ne' hden_pos.ne',
    Real.log_prod (fun _ _ => by positivity)]
  have hlog_den :
      Real.log (glaisherKinkelinConstant ^ k * (2 * Real.pi) ^ ((1 : ℝ) / 4) *
          ((k : ℝ) * Real.exp (-3 / 2) * n) ^ ((k : ℝ) * ((n : ℝ) * (n + 1) / 2)) *
          (2 * Real.pi * k * Real.exp ((k : ℝ) / 2 - 1) * n) ^ ((n : ℝ) / 2) *
          (n : ℝ) ^ (((k : ℝ) ^ 2 + 3 * k + 1) / (12 * k))) =
        k * Real.log glaisherKinkelinConstant + Real.log (2 * Real.pi) / 4 +
          (k : ℝ) * ((n : ℝ) * (n + 1) / 2) * (Real.log k - 3 / 2 + Real.log n) +
          (n : ℝ) / 2 * (Real.log (2 * Real.pi) + Real.log k + ((k : ℝ) / 2 - 1) + Real.log n) +
          ((k : ℝ) ^ 2 + 3 * k + 1) / (12 * k) * Real.log n := by
    simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_rpow, Real.log_exp]
    ring
  rw [hlog_den]
  have ht : ∀ ν ∈ Finset.Icc 1 n, Real.log ((k * ν).factorial : ℝ) =
      k * Real.log k * ν + k * ((ν : ℝ) * Real.log ν) - k * ν +
        Real.log (2 * Real.pi) / 2 + Real.log k / 2 + Real.log ν / 2 +
        stirlingRemainder (k * ν) := by
    intro ν hν
    have hν0 : 0 < ν := (Finset.mem_Icc.mp hν).1
    rw [log_factorial_stirlingRemainder (k * ν) (Nat.mul_pos hk hν0)]
    push_cast
    simp (disch := positivity) only [Real.log_mul]
    ring
  rw [Finset.sum_congr rfl ht]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div, sum_Icc_cast_aux, sum_Icc_log_aux, Finset.sum_const,
    Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  unfold weightedError weightedMain weightedLog factorialError factorialMain
  field_simp
  ring

private theorem sum_Icc_inv_cube_bound (n : ℕ) :
    (∑ ν ∈ Finset.Icc 1 n, (1 : ℝ) / (ν : ℝ) ^ 3) ≤ 2 := by
  have hsq (m : ℕ) : (∑ ν ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / (ν : ℝ) ^ 2) ≤
      2 - 1 / ((m : ℝ) + 1) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have he : (1 : ℝ) / ((m : ℝ) + 2) ^ 2 ≤
          1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
        field_simp
        nlinarith
      push_cast at ih ⊢
      rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]
      linarith
  have hle : (∑ ν ∈ Finset.Icc 1 n, (1 : ℝ) / (ν : ℝ) ^ 3) ≤
      ∑ ν ∈ Finset.Icc 1 n, (1 : ℝ) / (ν : ℝ) ^ 2 := by
    apply Finset.sum_le_sum
    intro ν hν
    have hν1 : (1 : ℝ) ≤ ν := by exact_mod_cast (Finset.mem_Icc.mp hν).1
    gcongr
    nlinarith
  refine hle.trans ?_
  cases n with
  | zero => norm_num
  | succ m => exact (hsq m).trans (sub_le_self _ (by positivity))

private theorem log_factorialProductConstant_euler_bounds (k : ℕ) (hk : 0 < k) :
    Real.eulerMascheroniConstant / (12 * (k : ℝ)) - 1 / (180 * (k : ℝ) ^ 3) ≤
        Real.log (factorialProductConstant k) ∧
      Real.log (factorialProductConstant k) ≤
        Real.eulerMascheroniConstant / (12 * (k : ℝ)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hg := Real.tendsto_harmonic_sub_log.div_const (12 * (k : ℝ))
  have hF := sum_stirlingRemainder_limit_aux k hk
  have hinv (n : ℕ) : (∑ ν ∈ Finset.Icc 1 n, (1 : ℝ) / ν) = harmonic n := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp only [one_div]
  constructor
  · apply le_of_tendsto_of_tendsto (hg.sub_const (1 / (180 * (k : ℝ) ^ 3))) hF
    filter_upwards [] with n
    have hs : ∑ ν ∈ Finset.Icc 1 n,
        ((1 : ℝ) / ν / (12 * k) - 1 / (360 * (k : ℝ) ^ 3) * (1 / (ν : ℝ) ^ 3)) ≤
        ∑ ν ∈ Finset.Icc 1 n, stirlingRemainder (k * ν) := by
      apply Finset.sum_le_sum
      intro ν hν
      have hν0 : 0 < ν := (Finset.mem_Icc.mp hν).1
      have h := stirlingRemainder_lower_cube (k * ν) (Nat.mul_pos hk hν0)
      convert h using 1
      push_cast
      field_simp
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, hinv] at hs
    have hb := mul_le_mul_of_nonneg_left (sum_Icc_inv_cube_bound n)
      (by positivity : 0 ≤ 1 / (360 * (k : ℝ) ^ 3))
    have he : 1 / (360 * (k : ℝ) ^ 3) * 2 = 1 / (180 * (k : ℝ) ^ 3) := by ring
    rw [he] at hb
    rw [sub_div]
    linarith
  · apply le_of_tendsto_of_tendsto hF hg
    filter_upwards [] with n
    rw [sub_div, ← hinv]
    gcongr
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro ν hν
    have hν0 : 0 < ν := (Finset.mem_Icc.mp hν).1
    have h := (stirlingRemainder_bounds (k * ν) (Nat.mul_pos hk hν0)).2
    push_cast at h
    convert h using 1
    field_simp

/-- **The factorial-product constants decrease strictly to $1$.** The sequence
$(F_k)_{k \ge 1}$ of factorial-product constants is strictly decreasing, and $F_k \to 1$ as
$k \to \infty$.

Source: Bernd C. Kellner, *Asymptotic Products of Binomial and Multinomial Coefficients
Revisited*, INTEGERS 24 (2024), Article A59, Corollary 2. -/
public theorem factorialProductConstant_strictAnti_tendsto_one :
    StrictAnti (fun k : ℕ => factorialProductConstant (k + 1)) ∧
      Tendsto factorialProductConstant atTop (𝓝 1) := by
  have hγ := Real.one_half_lt_eulerMascheroniConstant
  constructor
  · apply strictAnti_nat_of_succ_lt
    intro k
    have hk : 0 < k + 1 := by omega
    have hkr : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hl := (log_factorialProductConstant_euler_bounds (k + 1) hk).1
    have hu := (log_factorialProductConstant_euler_bounds (k + 2) (by omega)).2
    have hlt : Real.log (factorialProductConstant (k + 2)) <
        Real.log (factorialProductConstant (k + 1)) := by
      apply lt_of_le_of_lt hu
      apply lt_of_lt_of_le _ hl
      push_cast
      rw [lt_sub_iff_add_lt, ← sub_pos]
      have hdiff :
          Real.eulerMascheroniConstant / (12 * ((k : ℝ) + 1)) -
              (Real.eulerMascheroniConstant / (12 * ((k : ℝ) + 2)) +
                1 / (180 * ((k : ℝ) + 1) ^ 3)) =
            (15 * Real.eulerMascheroniConstant * ((k : ℝ) + 1) ^ 2 - ((k : ℝ) + 2)) /
              (180 * ((k : ℝ) + 1) ^ 3 * ((k : ℝ) + 2)) := by
        field_simp
        ring
      rw [hdiff]
      apply div_pos _ (by positivity)
      nlinarith
    have hpos1 := factorialProductConstant_pos (k + 1)
    have hpos2 := factorialProductConstant_pos (k + 2)
    rwa [Real.log_lt_log_iff hpos2 hpos1] at hlt
  · have hlog_zero :
        Tendsto (fun k : ℕ => Real.log (factorialProductConstant k)) atTop (𝓝 0) := by
      have hupper : Tendsto (fun k : ℕ => Real.eulerMascheroniConstant / (12 * (k : ℝ)))
          atTop (𝓝 0) := by
        have ht : Tendsto (fun k : ℕ => (12 * (k : ℝ))) atTop atTop :=
          tendsto_atTop_mono (fun k => by
            have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            nlinarith) tendsto_natCast_atTop_atTop
        simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
          (tendsto_inv_atTop_zero.comp ht).const_mul Real.eulerMascheroniConstant
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with k hk
        have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have hl := (log_factorialProductConstant_euler_bounds k hk).1
        have h0 :
            0 ≤ Real.eulerMascheroniConstant / (12 * (k : ℝ)) - 1 / (180 * (k : ℝ) ^ 3) := by
          rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
          have hk3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
          nlinarith
        linarith
      · filter_upwards [eventually_gt_atTop 0] with k hk
        exact (log_factorialProductConstant_euler_bounds k hk).2
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog_zero
    rw [Real.exp_zero] at hexp
    refine hexp.congr (fun k => ?_)
    exact Real.exp_log (factorialProductConstant_pos k)

/-- **Bounds for the binomial-product constants.** Let $a$ and $b$ be natural numbers with
$1 \le b < a$, and let $F_k$ denote the factorial-product constants. Then
$c_{a,b} = F_a / (F_b F_{a-b})$ satisfies
$$\frac{F_2}{F_1^2} \le c_{a,b} < 1,$$
that is, $c_{2,1} \le c_{a,b} < 1$.

Source: Bernd C. Kellner, *Asymptotic Products of Binomial and Multinomial Coefficients
Revisited*, INTEGERS 24 (2024), Article A59, Lemma 4. -/
public theorem factorialProductConstant_ratio_mem_Ico (a b : ℕ) (hb : 1 ≤ b)
    (hab : b < a) :
    factorialProductConstant a / (factorialProductConstant b * factorialProductConstant (a - b))
      ∈ Set.Ico (factorialProductConstant 2 / factorialProductConstant 1 ^ 2) 1 := by
  have hc : 1 ≤ a - b := by omega
  have hsum : ∑ i : Fin 2, ![b, a - b] i = a := by
    simp [Fin.sum_univ_two]
    omega
  have hprod : ∏ i : Fin 2, factorialProductConstant (![b, a - b] i) =
      factorialProductConstant b * factorialProductConstant (a - b) := by
    simp [Fin.prod_univ_two]
  have hlt1 : factorialProductConstant a /
      (factorialProductConstant b * factorialProductConstant (a - b)) < 1 := by
    have h := (tendsto_prod_multinomial_div 2 le_rfl ![b, a - b] (by
      intro i
      fin_cases i <;> simpa)).2.2
    simpa only [hsum, hprod] using h
  refine ⟨?_, hlt1⟩
  by_cases ha2 : a = 2
  · have hb1 : b = 1 := by omega
    subst ha2; subst hb1
    norm_num [sq]
  · have ha3 : 3 ≤ a := by omega
    have hposL : 0 < factorialProductConstant 2 / factorialProductConstant 1 ^ 2 := by
      have := factorialProductConstant_pos 1
      have := factorialProductConstant_pos 2
      positivity
    have hposR : 0 < factorialProductConstant a /
        (factorialProductConstant b * factorialProductConstant (a - b)) := by
      have := factorialProductConstant_pos a
      have := factorialProductConstant_pos b
      have := factorialProductConstant_pos (a - b)
      positivity
    rw [← Real.log_le_log_iff hposL hposR]
    rw [Real.log_div (factorialProductConstant_pos 2).ne' (by
      have := factorialProductConstant_pos 1; positivity),
      Real.log_pow, Nat.cast_ofNat,
      Real.log_div (factorialProductConstant_pos a).ne' (by
        have := factorialProductConstant_pos b
        have := factorialProductConstant_pos (a - b)
        positivity),
      Real.log_mul (factorialProductConstant_pos b).ne'
        (factorialProductConstant_pos (a - b)).ne']
    have h1 := (log_factorialProductConstant_euler_bounds 1 (by omega)).1
    have h2 := (log_factorialProductConstant_euler_bounds 2 (by omega)).2
    have hb_u := (log_factorialProductConstant_euler_bounds b (by omega)).2
    have hc_u := (log_factorialProductConstant_euler_bounds (a - b) (by omega)).2
    have ha_l := (log_factorialProductConstant_euler_bounds a (by omega)).1
    have hinv := (inv_add_inv_sub_inv_add_bounds b (a - b) hb hc (by omega)).2
    have hinvR : 1 / (b : ℝ) + 1 / ((a - b : ℕ) : ℝ) - 1 / (a : ℝ) ≤ 7 / 6 := by
      have hq : ((1 / (b : ℚ) + 1 / ((a - b : ℕ) : ℚ) -
          1 / ((b : ℚ) + ((a - b : ℕ) : ℚ)) : ℚ) : ℝ) ≤ ((7 / 6 : ℚ) : ℝ) :=
        Rat.cast_le.mpr hinv
      push_cast at hq
      have habR : (b : ℝ) + ((a - b : ℕ) : ℝ) = (a : ℝ) := by
        exact_mod_cast Nat.add_sub_of_le hab.le
      rwa [habR] at hq
    have haR : (3 : ℝ) ≤ a := by exact_mod_cast ha3
    have ha3_le : 1 / (180 * (a : ℝ) ^ 3) ≤ 1 / (180 * 27 : ℝ) := by
      have hcube : (27 : ℝ) ≤ (a : ℝ) ^ 3 := by nlinarith [sq_nonneg ((a : ℝ) - 3)]
      gcongr
    have hγ := Real.one_half_lt_eulerMascheroniConstant
    have hγ0 : 0 < Real.eulerMascheroniConstant := by linarith
    have hcomb :
        Real.eulerMascheroniConstant / (12 * (b : ℝ)) +
            Real.eulerMascheroniConstant / (12 * ((a - b : ℕ) : ℝ)) -
            Real.eulerMascheroniConstant / (12 * (a : ℝ)) =
          Real.eulerMascheroniConstant / 12 *
            (1 / (b : ℝ) + 1 / ((a - b : ℕ) : ℝ) - 1 / (a : ℝ)) := by
      ring
    have hmul :
        Real.eulerMascheroniConstant / 12 *
            (1 / (b : ℝ) + 1 / ((a - b : ℕ) : ℝ) - 1 / (a : ℝ)) ≤
          Real.eulerMascheroniConstant / 12 * (7 / 6) :=
      mul_le_mul_of_nonneg_left hinvR (by positivity)
    norm_num at h1 h2
    linarith

private theorem factorialProductComparison_ratio_eq (a b : ℕ) (hb : 1 ≤ b) (hab : b < a)
    (x : ℝ) (hx : 0 < x) :
    factorialProductComparison a x /
        (factorialProductComparison b x * factorialProductComparison (a - b) x) =
      binomialProductComparison a b x := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hc0 : (0 : ℝ) < ((a - b : ℕ) : ℝ) := by exact_mod_cast (show 0 < a - b by omega)
  have hab_r : (b : ℝ) + ((a - b : ℕ) : ℝ) = a := by
    exact_mod_cast Nat.add_sub_of_le hab.le
  have hLpos : 0 < factorialProductComparison a x /
      (factorialProductComparison b x * factorialProductComparison (a - b) x) := by
    unfold factorialProductComparison
    positivity
  have hRpos : 0 < binomialProductComparison a b x := by
    unfold binomialProductComparison
    positivity
  rw [← Real.log_injOn_pos.eq_iff hLpos hRpos]
  have hlogF (k : ℕ) (hk : 0 < k) :
      Real.log (factorialProductComparison k x) =
        k * Real.log k * (x * (x + 1) / 2) +
          x / 2 * (Real.log (2 * Real.pi) + Real.log k + Real.log x - 1) +
          (3 * (k : ℝ) + 1) / (12 * k) * Real.log x := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    unfold factorialProductComparison
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity), Real.log_rpow (by positivity), Real.log_rpow hx,
      Real.log_pow, Real.log_mul (by positivity) hx.ne',
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) hk0.ne', Real.log_exp]
    ring
  rw [Real.log_div (by unfold factorialProductComparison; positivity)
      (by unfold factorialProductComparison; positivity),
    Real.log_mul (by unfold factorialProductComparison; positivity)
      (by unfold factorialProductComparison; positivity),
    hlogF a (by omega), hlogF b (by omega), hlogF (a - b) (by omega)]
  unfold binomialProductComparison
  simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_rpow, Real.log_pow,
    Real.log_exp]
  have hcoeff :
      (3 * (a : ℝ) + 1) / (12 * a) - (3 * (b : ℝ) + 1) / (12 * b) -
          (3 * ((a - b : ℕ) : ℝ) + 1) / (12 * ((a - b : ℕ) : ℝ)) =
        (1 / (a : ℝ) - (a : ℝ) / ((b : ℝ) * ((a - b : ℕ) : ℝ))) / 12 - 1 / 4 := by
    field_simp
    rw [← hab_r]
    ring
  linear_combination hcoeff * Real.log x

/-- **Asymptotics of products of binomial coefficients $\binom{an}{bn}$.** Let $a > b \ge 1$ be
natural numbers, let $F_k$ denote the factorial product constants and $P_{a,b}$ the binomial
comparison function, and put $c_{a,b} = F_a / (F_b F_{a-b})$ and
$C_{a,b} = c_{a,b} (2\pi)^{-1/4}$. Then $\prod_{n=1}^{m} \binom{an}{bn} / P_{a,b}(m) \to C_{a,b}$
as $m \to \infty$; moreover $C_{2,1} \le C_{a,b} < (2\pi)^{-1/4}$ and $c_{2,1} \le c_{a,b} < 1$,
where $c_{2,1} = F_2 / F_1^2$ and $C_{2,1} = c_{2,1} (2\pi)^{-1/4}$.

The decimal approximations of the constants are not part of this statement.

Source: Bernd C. Kellner, *Asymptotic Products of Binomial and Multinomial Coefficients
Revisited*, INTEGERS 24 (2024), Article A59, Theorem 6. -/
public theorem tendsto_prod_choose_div (a b : ℕ) (hb : 1 ≤ b) (hab : b < a) :
    Tendsto (fun m : ℕ => (∏ n ∈ Finset.Icc 1 m, ((a * n).choose (b * n) : ℝ)) /
        binomialProductComparison a b m)
      atTop (𝓝 (factorialProductConstant a /
        (factorialProductConstant b * factorialProductConstant (a - b)) *
          (2 * Real.pi) ^ (-(1 : ℝ) / 4))) ∧
      factorialProductConstant a /
          (factorialProductConstant b * factorialProductConstant (a - b)) *
          (2 * Real.pi) ^ (-(1 : ℝ) / 4) ∈
        Set.Ico (factorialProductConstant 2 / factorialProductConstant 1 ^ 2 *
          (2 * Real.pi) ^ (-(1 : ℝ) / 4)) ((2 * Real.pi) ^ (-(1 : ℝ) / 4)) ∧
      factorialProductConstant a /
          (factorialProductConstant b * factorialProductConstant (a - b)) ∈
        Set.Ico (factorialProductConstant 2 / factorialProductConstant 1 ^ 2) 1 := by
  have hc : 1 ≤ a - b := by omega
  have hmem := factorialProductConstant_ratio_mem_Ico a b hb hab
  have hpi : 0 < (2 * Real.pi) ^ (-(1 : ℝ) / 4) := by positivity
  refine ⟨?_, ⟨mul_le_mul_of_nonneg_right hmem.1 hpi.le, ?_⟩, hmem⟩
  · have hmult := (tendsto_prod_multinomial_div 2 le_rfl ![b, a - b] (by
      intro i
      fin_cases i <;> simpa)).1
    have hsum : ∑ i : Fin 2, ![b, a - b] i = a := by
      simp [Fin.sum_univ_two]
      omega
    have hprodF : ∏ i : Fin 2, factorialProductConstant (![b, a - b] i) =
        factorialProductConstant b * factorialProductConstant (a - b) := by
      simp [Fin.prod_univ_two]
    have hexp : ((1 - ((2 : ℕ) : ℝ)) / 4 : ℝ) = -(1 : ℝ) / 4 := by norm_num
    rw [hsum, hprodF, hexp] at hmult
    refine hmult.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hden : factorialProductComparison a m /
        (∏ i : Fin 2, factorialProductComparison (![b, a - b] i) m) =
        binomialProductComparison a b m := by
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact factorialProductComparison_ratio_eq a b hb hab m (by exact_mod_cast hm)
    rw [hden]
    congr 1
    apply Finset.prod_congr rfl
    intro n _
    have hmn : Nat.multinomial Finset.univ (fun i : Fin 2 => ![b, a - b] i * n) =
        (a * n).choose (b * n) := by
      have hfac := Nat.multinomial_spec Finset.univ (fun i : Fin 2 => ![b, a - b] i * n)
      simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hfac
      have hadd : b * n + (a - b) * n = a * n := by
        rw [← add_mul, Nat.add_sub_of_le hab.le]
      rw [hadd] at hfac
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_right n hab.le)
      have hsub : a * n - b * n = (a - b) * n := (Nat.sub_mul a b n).symm
      rw [hsub] at hch
      have hpos : 0 < (b * n).factorial * ((a - b) * n).factorial := by positivity
      exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)
    rw [hmn]
  · simpa only [one_mul] using mul_lt_mul_of_pos_right hmem.2 hpi

private theorem prod_pow_div_factorial_eq_prod_choose (n : ℕ) :
    (∏ ν ∈ Finset.Icc 1 n, ((ν : ℝ) ^ ν / (ν.factorial : ℝ))) =
      ∏ ν ∈ Finset.Icc 1 n, (n.choose ν : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_Icc_succ_top (by omega)]
    rw [Nat.choose_self, Nat.cast_one, mul_one]
    have hratio :
        ∏ ν ∈ Finset.Icc 1 n, ((n + 1).choose ν : ℝ) =
          (∏ ν ∈ Finset.Icc 1 n, (n.choose ν : ℝ)) *
            (((n : ℝ) + 1) ^ n / (n.factorial : ℝ)) := by
      have hstep : ∀ ν ∈ Finset.Icc 1 n,
          ((n + 1).choose ν : ℝ) =
            (n.choose ν : ℝ) * (((n : ℝ) + 1) / ((n + 1 - ν : ℕ) : ℝ)) := by
        intro ν hν
        have hle : ν ≤ n := (Finset.mem_Icc.mp hν).2
        have hne : ((n + 1 - ν : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (show n + 1 - ν ≠ 0 by omega)
        rw [mul_div_assoc', eq_div_iff hne]
        have hnat : (n + 1).choose ν * (n + 1 - ν) = n.choose ν * (n + 1) := by
          have h1 := Nat.choose_mul_factorial_mul_factorial (show ν ≤ n + 1 by omega)
          have h2 := Nat.choose_mul_factorial_mul_factorial hle
          have h3 : (n + 1 - ν).factorial = (n + 1 - ν) * (n - ν).factorial := by
            have : n + 1 - ν = (n - ν) + 1 := by omega
            rw [this, Nat.factorial_succ]
          have h4 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
          have hpos : 0 < ν.factorial * (n - ν).factorial := by positivity
          apply Nat.eq_of_mul_eq_mul_right hpos
          calc
            (n + 1).choose ν * (n + 1 - ν) * (ν.factorial * (n - ν).factorial)
                = (n + 1).choose ν * ν.factorial * ((n + 1 - ν) * (n - ν).factorial) := by ring
            _ = (n + 1).choose ν * ν.factorial * (n + 1 - ν).factorial := by rw [← h3]
            _ = (n + 1).factorial := h1
            _ = (n + 1) * n.factorial := h4
            _ = (n + 1) * (n.choose ν * ν.factorial * (n - ν).factorial) := by rw [h2]
            _ = n.choose ν * (n + 1) * (ν.factorial * (n - ν).factorial) := by ring
        exact_mod_cast hnat
      rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_div_distrib,
        Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
      congr 2
      have hfac : ∏ ν ∈ Finset.Icc 1 n, ((n + 1 - ν : ℕ) : ℝ) = (n.factorial : ℝ) := by
        have hnat : ∏ ν ∈ Finset.Icc 1 n, (n + 1 - ν) = n.factorial := by
          have hbij : ∏ ν ∈ Finset.Icc 1 n, (n + 1 - ν) = ∏ k ∈ Finset.Icc 1 n, k := by
            refine Finset.prod_bij (fun ν _ => n + 1 - ν) ?_ ?_ ?_ ?_
            · intro ν hν; simp only [Finset.mem_Icc] at hν ⊢; omega
            · intro ν₁ hν₁ ν₂ hν₂ h; simp only [Finset.mem_Icc] at hν₁ hν₂; omega
            · intro k hk
              refine ⟨n + 1 - k, ?_, by simp only [Finset.mem_Icc] at hk; omega⟩
              simp only [Finset.mem_Icc] at hk ⊢; omega
            · intro _ _; rfl
          rw [hbij]
          have hprod_icc : ∀ r : ℕ, ∏ k ∈ Finset.Icc 1 r, k = r.factorial := by
            intro r
            induction r with
            | zero => simp
            | succ m ihm =>
              rw [Finset.prod_Icc_succ_top (by omega), ihm, Nat.factorial_succ, mul_comm]
          exact hprod_icc n
        exact_mod_cast hnat
      exact hfac
    rw [hratio]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

private theorem tendsto_finset_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n => ∏ i ∈ s, f i n) atTop (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem tendsto_choose_mul_div_pow (ν : ℕ) :
    Tendsto (fun a : ℕ => ((a * ν).choose ν : ℝ) / (a : ℝ) ^ ν)
      atTop (𝓝 ((ν : ℝ) ^ ν / (ν.factorial : ℝ))) := by
  have hdesc : ∀ a : ℕ, 1 ≤ a →
      ((a * ν).choose ν : ℝ) / (a : ℝ) ^ ν =
        (∏ j ∈ Finset.range ν, ((ν : ℝ) - (j : ℝ) / (a : ℝ))) /
          (ν.factorial : ℝ) := by
    intro a ha
    have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
    have hch : ((a * ν).choose ν : ℝ) * (ν.factorial : ℝ) =
        ∏ j ∈ Finset.range ν, (((a * ν : ℕ) : ℝ) - (j : ℝ)) := by
      have hnat : (a * ν).choose ν * ν.factorial = (a * ν).descFactorial ν := by
        rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
      have hcast : ((a * ν).choose ν : ℝ) * (ν.factorial : ℝ) =
          ((a * ν).descFactorial ν : ℝ) := by exact_mod_cast hnat
      rw [hcast, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro j hj
      have hjlt : j < ν := Finset.mem_range.mp hj
      have hle : j ≤ a * ν := by
        calc
          j ≤ ν := hjlt.le
          _ = 1 * ν := (one_mul ν).symm
          _ ≤ a * ν := Nat.mul_le_mul_right ν ha
      exact Nat.cast_sub (R := ℝ) hle
    have hprod :
        (∏ j ∈ Finset.range ν, ((ν : ℝ) - (j : ℝ) / (a : ℝ))) * (a : ℝ) ^ ν =
          ∏ j ∈ Finset.range ν, (((a * ν : ℕ) : ℝ) - (j : ℝ)) := by
      have hpow : (a : ℝ) ^ ν = ∏ _j ∈ Finset.range ν, (a : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hpow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [Nat.cast_mul]
      field_simp [ha0]
    have hfac0 : (ν.factorial : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff (pow_ne_zero ν ha0) hfac0, hch, ← hprod]
  have hlim : Tendsto (fun a : ℕ =>
      (∏ j ∈ Finset.range ν, ((ν : ℝ) - (j : ℝ) / (a : ℝ))) / (ν.factorial : ℝ))
      atTop (𝓝 ((ν : ℝ) ^ ν / (ν.factorial : ℝ))) := by
    have hprod_lim :
        Tendsto (fun a : ℕ => ∏ j ∈ Finset.range ν, ((ν : ℝ) - (j : ℝ) / (a : ℝ)))
          atTop (𝓝 (∏ _j ∈ Finset.range ν, (ν : ℝ))) := by
      refine tendsto_finset_prod_real _ _ _ (fun j _ => ?_)
      have hj : Tendsto (fun a : ℕ => (j : ℝ) / (a : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (j : ℝ)
      simpa only [sub_zero] using tendsto_const_nhds.sub hj
    rw [Finset.prod_const, Finset.card_range] at hprod_lim
    exact hprod_lim.div_const _
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with a ha
  exact (hdesc a ha).symm

private theorem tendsto_one_add_inv_pow_exp_aux :
    Tendsto (fun m : ℕ => (1 + 1 / (m : ℝ)) ^ m) atTop (𝓝 (Real.exp 1)) := by
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * (Real.log (1 + t) - Real.log 1))
      (𝓝[≠] 0) (𝓝 1) := by
    have hd : HasDerivAt Real.log (1 : ℝ)⁻¹ 1 := Real.hasDerivAt_log one_ne_zero
    rw [inv_one] at hd
    simpa only [smul_eq_mul] using hd.tendsto_slope_zero
  have hinv_nhds : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [Function.comp_def, one_div] using
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    exact (div_pos one_pos hm0).ne'
  have hlog : Tendsto (fun m : ℕ => (m : ℝ) * Real.log (1 + 1 / (m : ℝ))) atTop (𝓝 1) := by
    refine (hslope.comp hinv_nhds).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp only [Function.comp_def, Real.log_one, sub_zero, one_div, inv_inv]
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hpos : 0 < 1 + 1 / (m : ℝ) := by positivity
  simp only [Function.comp_def]
  rw [← Real.log_pow, Real.exp_log (pow_pos hpos m)]

/-- **Pascal-row asymptotics as a limit of binomial-product asymptotics.** Let $F_k$ denote the
factorial product constants and $P_{a,b}$ the binomial comparison functions, and let
$n \in \mathbb{N}$ and $x > 0$ be real. Then, as $a \to \infty$ through the natural
numbers, $\frac{F_a}{F_1 F_{a-1}} (2\pi)^{-1/4} \to \left(F_1 (2\pi)^{1/4}\right)^{-1}$,
$a^{-n(n+1)/2} \prod_{\nu=1}^{n} \binom{a\nu}{\nu} \to \prod_{\nu=1}^{n} \binom{n}{\nu}$, and
$a^{-x(x+1)/2} P_{a,1}(x) \to e^{x^2/2 + x} / \left((2\pi)^{x/2} x^{x/2 + 1/3}\right)$.

Kellner (Theorem 11) states $n \ge 1$ and does not state the range of $x$; the statement for
all $n \in \mathbb{N}$ (including $n = 0$) and $x > 0$ is derived here.

Source: Bernd C. Kellner, *Asymptotic Products of Binomial and Multinomial Coefficients
Revisited*, INTEGERS 24 (2024), Article A59, Theorem 11. -/
public theorem tendsto_binomialProduct_limit_row (n : ℕ) (x : ℝ)
    (hx : 0 < x) :
    Tendsto (fun a : ℕ => factorialProductConstant a /
        (factorialProductConstant 1 * factorialProductConstant (a - 1)) *
          (2 * Real.pi) ^ (-(1 : ℝ) / 4))
      atTop (𝓝 ((factorialProductConstant 1 * (2 * Real.pi) ^ ((1 : ℝ) / 4))⁻¹)) ∧
    Tendsto (fun a : ℕ => (a : ℝ) ^ (-((n : ℝ) * (n + 1) / 2)) *
        ∏ ν ∈ Finset.Icc 1 n, ((a * ν).choose ν : ℝ))
      atTop (𝓝 (∏ ν ∈ Finset.Icc 1 n, (n.choose ν : ℝ))) ∧
    Tendsto (fun a : ℕ => (a : ℝ) ^ (-(x * (x + 1) / 2)) * binomialProductComparison a 1 x)
      atTop (𝓝 (Real.exp (x ^ 2 / 2 + x) /
        ((2 * Real.pi) ^ (x / 2) * x ^ (x / 2 + 1 / 3)))) := by
  refine ⟨?_, ?_, ?_⟩
  · have hF := factorialProductConstant_strictAnti_tendsto_one.2
    have hFpred : Tendsto (fun a : ℕ => factorialProductConstant (a - 1)) atTop (𝓝 1) :=
      hF.comp (tendsto_sub_atTop_nat 1)
    have hF1 : factorialProductConstant 1 ≠ 0 := (factorialProductConstant_pos 1).ne'
    have hlim := ((hF.div (tendsto_const_nhds.mul hFpred) (by simpa)).mul_const
      ((2 * Real.pi) ^ (-(1 : ℝ) / 4)))
    have heq : (1 : ℝ) / (factorialProductConstant 1 * 1) * (2 * Real.pi) ^ (-(1 : ℝ) / 4) =
        (factorialProductConstant 1 * (2 * Real.pi) ^ ((1 : ℝ) / 4))⁻¹ := by
      rw [mul_one, one_div, mul_inv, show (-(1 : ℝ) / 4 : ℝ) = -((1 : ℝ) / 4) by ring,
        Real.rpow_neg (by positivity)]
    rwa [heq] at hlim
  · have hprod : Tendsto (fun a : ℕ =>
        ∏ ν ∈ Finset.Icc 1 n, (((a * ν).choose ν : ℝ) / (a : ℝ) ^ ν))
        atTop (𝓝 (∏ ν ∈ Finset.Icc 1 n, ((ν : ℝ) ^ ν / (ν.factorial : ℝ)))) :=
      tendsto_finset_prod_real _ _ _ (fun ν _ => tendsto_choose_mul_div_pow ν)
    rw [prod_pow_div_factorial_eq_prod_choose n] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with a ha
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    rw [Finset.prod_div_distrib, div_eq_mul_inv, mul_comm]
    congr 1
    rw [Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ ν ∈ Finset.Icc 1 n, ν = n * (n + 1) / 2 := by
      have hR := sum_Icc_cast_aux n
      have h2 : 2 * ∑ ν ∈ Finset.Icc 1 n, ν = n * (n + 1) := by
        have : (2 * ∑ ν ∈ Finset.Icc 1 n, ν : ℝ) = (n : ℝ) * (n + 1) := by
          push_cast; linarith
        exact_mod_cast this
      omega
    have hdiv : ((n * (n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) * (n + 1) / 2 := by
      have heven : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
      have hcast : ((n * (n + 1) / 2 : ℕ) : ℝ) * 2 = ((n * (n + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel heven
      push_cast at hcast
      linarith
    rw [hsum, ← Real.rpow_natCast, hdiv, Real.rpow_neg ha0.le]
  · have hinv : Tendsto (fun a : ℕ => (1 : ℝ) / (a : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hratio : Tendsto (fun a : ℕ => (((a - 1 : ℕ) : ℝ) / (a : ℝ))) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      rw [sub_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with a ha
      have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
      rw [Nat.cast_sub ha, Nat.cast_one, sub_div, div_self ha0]
    have hbase : Tendsto (fun a : ℕ => ((1 : ℝ) + 1 / ((a - 1 : ℕ) : ℝ)) ^ (a - 1))
        atTop (𝓝 (Real.exp 1)) :=
      tendsto_one_add_inv_pow_exp_aux.comp (tendsto_sub_atTop_nat 1)
    have hterm1 : Tendsto (fun a : ℕ =>
        (((1 : ℝ) + 1 / ((a - 1 : ℕ) : ℝ)) ^ (a - 1)) ^ (x * (x + 1) / 2))
        atTop (𝓝 ((Real.exp 1) ^ (x * (x + 1) / 2))) :=
      (Real.continuousAt_rpow_const _ _ (Or.inl (Real.exp_pos 1).ne')).tendsto.comp hbase
    have hexp2 : Tendsto (fun a : ℕ =>
        (1 / (a : ℝ) - (a : ℝ) / (1 * ((a - 1 : ℕ) : ℝ))) / 12 - 1 / 4)
        atTop (𝓝 (-(1 : ℝ) / 3)) := by
      have hrec : Tendsto (fun a : ℕ => (a : ℝ) / ((a - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        simpa only [inv_one] using hratio.inv₀ (by norm_num) |>.congr' (by
          filter_upwards [eventually_ge_atTop 2] with a ha
          simp only [inv_div])
      have h := ((hinv.sub hrec).div_const 12).sub_const (1 / 4)
      have heq : (0 - (1 : ℝ)) / 12 - 1 / 4 = -(1 : ℝ) / 3 := by norm_num
      rw [heq] at h
      exact h.congr (fun a => by ring)
    have hterm2 : Tendsto (fun a : ℕ =>
        x ^ ((1 / (a : ℝ) - (a : ℝ) / (1 * ((a - 1 : ℕ) : ℝ))) / 12 - 1 / 4))
        atTop (𝓝 (x ^ (-(1 : ℝ) / 3))) :=
      (Real.continuousAt_const_rpow hx.ne').tendsto.comp hexp2
    have hterm3 : Tendsto (fun a : ℕ =>
        (2 * Real.pi / Real.exp 1 * (1 * ((a - 1 : ℕ) : ℝ) / (a : ℝ)) * x) ^ (x / 2))
        atTop (𝓝 ((2 * Real.pi / Real.exp 1 * x) ^ (x / 2))) := by
      have hinner : Tendsto (fun a : ℕ =>
          2 * Real.pi / Real.exp 1 * (1 * ((a - 1 : ℕ) : ℝ) / (a : ℝ)) * x)
          atTop (𝓝 (2 * Real.pi / Real.exp 1 * x)) := by
        have h := ((hratio.const_mul (2 * Real.pi / Real.exp 1)).mul_const x)
        simpa only [one_mul, mul_one] using h
      exact (Real.continuousAt_rpow_const _ _ (Or.inl (by positivity))).tendsto.comp hinner
    have hcomb := (hterm1.mul hterm2).div hterm3 (by positivity)
    have hlim_eq :
        (Real.exp 1) ^ (x * (x + 1) / 2) * x ^ (-(1 : ℝ) / 3) /
            (2 * Real.pi / Real.exp 1 * x) ^ (x / 2) =
          Real.exp (x ^ 2 / 2 + x) / ((2 * Real.pi) ^ (x / 2) * x ^ (x / 2 + 1 / 3)) := by
      rw [← Real.exp_mul, one_mul,
        Real.mul_rpow (by positivity) hx.le,
        Real.div_rpow (by positivity) (Real.exp_pos 1).le,
        ← Real.exp_mul, one_mul]
      have hpowx : x ^ (x / 2 + 1 / 3) = x ^ (x / 2) * x ^ ((1 : ℝ) / 3) :=
        Real.rpow_add hx (x / 2) (1 / 3)
      have hneg : x ^ (-(1 : ℝ) / 3) = (x ^ ((1 : ℝ) / 3))⁻¹ := by
        rw [show (-(1 : ℝ) / 3 : ℝ) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hx.le]
      have hexp_eq : Real.exp (x ^ 2 / 2 + x) =
          Real.exp (x * (x + 1) / 2) * Real.exp (x / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hpowx, hneg, hexp_eq]
      field_simp
    rw [hlim_eq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with a ha
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have ha1 : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < a - 1 by omega)
    unfold binomialProductComparison
    have hpow_a : (a : ℝ) ^ (-(x * (x + 1) / 2)) *
        ((a : ℝ) ^ a / ((1 : ℝ) ^ 1 * ((a - 1 : ℕ) : ℝ) ^ (a - 1))) ^ (x * (x + 1) / 2) =
        (((1 : ℝ) + 1 / ((a - 1 : ℕ) : ℝ)) ^ (a - 1)) ^ (x * (x + 1) / 2) := by
      rw [Real.rpow_neg ha0.le, ← Real.inv_rpow ha0.le,
        ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      have h1 : (a : ℝ) ^ a = (a : ℝ) * (a : ℝ) ^ (a - 1) := by
        have ha_eq : a = (a - 1) + 1 := by omega
        calc
          (a : ℝ) ^ a = (a : ℝ) ^ ((a - 1) + 1) := by rw [← ha_eq]
          _ = (a : ℝ) ^ (a - 1) * (a : ℝ) := pow_succ (a : ℝ) (a - 1)
          _ = (a : ℝ) * (a : ℝ) ^ (a - 1) := mul_comm _ _
      have h2 : (1 : ℝ) + 1 / ((a - 1 : ℕ) : ℝ) = (a : ℝ) / ((a - 1 : ℕ) : ℝ) := by
        have hsub : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
        have hne : ((a - 1 : ℕ) : ℝ) ≠ 0 := ha1.ne'
        rw [one_add_div hne]
        congr 1
        linarith
      rw [h1, h2, div_pow, pow_one, one_mul]
      field_simp
    simp only [Pi.div_apply, Nat.cast_one]
    symm
    rw [← mul_div_assoc, ← mul_assoc, hpow_a]

end

end MetaMathlibExt
