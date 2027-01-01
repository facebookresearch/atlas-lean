/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.NumberTheory.MonotoneCharacterSums
import MathlibExt.NumberTheory.ArithmeticFunction.ElMarraki.Props
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
# Finite differences of Dirichlet series

At positive indices a difference with step `h` inserts the factor `1 - n^(-h)`. For large
`X`, take a nonprincipal character of positive modulus at most `X^512`, a real `s > 1`,
and `0 ≤ h ≤ X^(-m)`. Truncate at a power of `X` depending on `m` and the order of
differencing. Bound the initial segment absolutely and use monotone character sums
for the tails.
-/

open Finset Filter Real
open scoped Topology

namespace MathlibExt.Combinatorics.PrimeWalk

noncomputable section

/-- The weight `(1 - n^(-h))^j / n^s` for real exponents `s` and `h`, with real powers
and division interpreted in `ℝ`. -/
@[expose] public def weight (s h : ℝ) (j n : ℕ) : ℝ :=
  (1 - (n : ℝ) ^ (-h)) ^ j / (n : ℝ) ^ s

/-- The sum of complex coefficients against `weight s h j`, using the `tsum` convention. -/
@[expose] public def moment (f : ℕ → ℂ) (s h : ℝ) (j : ℕ) : ℂ :=
  ∑' n, weight s h j n * f n

variable {s h : ℝ} {j n : ℕ} {f : ℕ → ℂ}

/-- At a positive exponent the weight vanishes at the zero index. -/
public lemma weight_zero (hs : 0 < s) (h : ℝ) (j : ℕ) : weight s h j 0 = 0 := by
  simp [weight, Real.zero_rpow hs.ne']

/-- For nonnegative step, the weight lies between zero and `1 / n^s` at every natural index. -/
public lemma weight_bounds (s : ℝ) (hh : 0 ≤ h) (j n : ℕ) :
    0 ≤ weight s h j n ∧ weight s h j n ≤ 1 / (n : ℝ) ^ s := by
  have ha : (n : ℝ) ^ (-h) ≤ 1 := by
    rcases eq_or_ne n 0 with rfl | hn
    · by_cases h0 : h = 0
      · simp [h0]
      simp [Real.zero_rpow (neg_ne_zero.mpr h0)]
    calc
      _ ≤ (n : ℝ) ^ (0 : ℝ) :=
        rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (by linarith)
      _ = 1 := rpow_zero _
  exact ⟨div_nonneg (pow_nonneg (sub_nonneg.mpr ha) _) (by positivity),
    div_le_div_of_nonneg_right (pow_le_one₀ (sub_nonneg.mpr ha)
      (sub_le_self _ (by positivity))) (by positivity)⟩

/-- Increasing the order by one subtracts the weight at the shifted exponent.
This holds at positive exponents for all nonnegative steps. -/
public lemma weight_succ (hs : 0 < s) (hh : 0 ≤ h) (j n : ℕ) :
    weight s h (j + 1) n = weight s h j n - weight (s + h) h j n := by
  simp only [weight, pow_succ, Real.rpow_add_of_nonneg (Nat.cast_nonneg n) hs.le hh,
    Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv, mul_inv]
  ring

/-- At order zero and positive real exponent the weighted coefficient is an L-series term. -/
public lemma weight_term (hs : 0 < s) (h : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    weight s h 0 n * f n = LSeries.term f s n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [weight_zero hs]
  rw [LSeries.term_of_ne_zero hn]
  simp [weight, Complex.ofReal_cpow (Nat.cast_nonneg n), div_eq_mul_inv, mul_comm]

/-- For `s > 0`, the moment of order zero is the L-series evaluated at `s`. -/
public lemma moment_zero (hs : 0 < s) (h : ℝ) (f : ℕ → ℂ) :
    moment f s h 0 = LSeries f s := by
  simp only [moment, weight_term hs, LSeries]

/-- Absolute convergence of the L-series at a positive real exponent also gives summability
after any number of differences with nonnegative step. -/
public lemma summable_weight (hs : 0 < s) (hh : 0 ≤ h) (j : ℕ)
    (hf : LSeriesSummable f s) : Summable fun n => (weight s h j n : ℂ) * f n := by
  refine hf.norm.of_norm_bounded fun n => ?_
  rw [← weight_term hs h, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (weight_bounds s hh j n).1,
    abs_of_nonneg (weight_bounds s hh 0 n).1]
  exact mul_le_mul_of_nonneg_right (by simpa [weight] using (weight_bounds s hh j n).2)
    (norm_nonneg _)

/-- The moment of order `j + 1` is the difference of two moments of order `j` if the
L-series converges absolutely at `s > 0` and the step is nonnegative. -/
public lemma moment_succ (hs : 0 < s) (hh : 0 ≤ h) (j : ℕ) (hf : LSeriesSummable f s) :
    moment f s h (j + 1) = moment f s h j - moment f (s + h) h j := by
  have hf' : LSeriesSummable f ↑(s + h) := LSeriesSummable.of_re_le_re (by simpa) hf
  simp only [moment, weight_succ hs hh, Complex.ofReal_sub, sub_mul]
  exact (summable_weight hs hh j hf).tsum_sub (summable_weight (by positivity) hh j hf')

/-- On the positive integers below a natural cutoff, the sum of reciprocals is bounded
using `harmonic_le_one_add_log` by one plus the log of the cutoff. Zero contributes zero. -/
public lemma sum_inv_range_le (N : ℕ) :
    ∑ n ∈ range N, (n : ℝ)⁻¹ ≤ 1 + log N := by
  have hN := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hN
  simp only [Rat.cast_inv, Rat.cast_natCast] at hN
  apply le_trans (b := ∑ n ∈ range (N + 1), (n : ℝ)⁻¹)
  · rw [sum_range_succ]
    exact le_add_of_nonneg_right (by positivity)
  rw [← sum_range_add_sum_Ico _ (show 1 ≤ N + 1 by omega), Ico_add_one_right_eq_Icc]
  simpa using hN

/-- For `s ≥ 1`, the weights `(log n)^k / n^s` are decreasing in the weak sense from
`n ≥ exp k` onwards, by `MetaMathlibExt.ElMarraki.antitoneOn_log_rpow_div_rpow` for `k > 0`. -/
public lemma log_weight_antitone (hs : 1 ≤ s) (k : ℕ) {m n : ℕ} (hm : exp k ≤ m)
    (hmn : m ≤ n) : log n ^ k / (n : ℝ) ^ s ≤ log m ^ k / (m : ℝ) ^ s := by
  have hp := lt_of_lt_of_le (exp_pos _) hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [pow_zero]
    exact one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow hp.le hmn' (by linarith))
  have ha := MetaMathlibExt.ElMarraki.antitoneOn_log_rpow_div_rpow
    (show 0 < (k : ℝ) by positivity) (by linarith : 0 < s)
    (show (k : ℝ) ≤ s * k from le_mul_of_one_le_left (by positivity) hs)
  simpa only [Real.rpow_natCast] using ha hm (hm.trans hmn') hmn'

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private lemma tail_sum (hc : χ ≠ 1) (hs : 1 ≤ s) (hh : 0 ≤ h) (k j : ℕ)
    {N : ℕ} (hN : exp k ≤ N) (b : ℕ) :
    ‖∑ n ∈ Ico N b, (weight s h j n : ℂ) * ((log n : ℝ) ^ k * χ n)‖ ≤
      2 ^ j * q * (log N ^ k / N) := by
  have hp : 0 < (N : ℝ) := (exp_pos _).trans_le hN
  have hN1 : 1 ≤ (N : ℝ) := (one_le_exp (by positivity)).trans hN
  have hl := log_natCast_nonneg N
  induction j generalizing s with
  | zero =>
    simp only [pow_zero, one_mul, sum_Ico_eq_sum_range]
    let g (n : ℕ) := log n ^ k / (n : ℝ) ^ s
    have he (n : ℕ) :
        (weight s h 0 n : ℂ) * ((log n : ℝ) ^ k * χ n) = g n • χ n := by
      rw [Complex.real_smul]
      simp [weight, g, div_eq_mul_inv, mul_left_comm, mul_assoc]
    simp_rw [he]
    cases b - N with
    | zero => simp only [sum_range_zero, norm_zero]; positivity
    | succ b =>
      have hm : AntitoneOn g (Set.Icc N (N + b)) := by
        intro x hx y _ hxy
        exact log_weight_antitone hs k (hN.trans (by exact_mod_cast hx.1)) hxy
      refine (DirichletCharacter.norm_sum_monotone_weights hc g N b (.inr hm)).trans ?_
      have hd : g (N + b) ≤ g N := log_weight_antitone hs k hN (by omega)
      have he' : 0 ≤ g (N + b) :=
        div_nonneg (pow_nonneg (log_natCast_nonneg _) _) (by positivity)
      rw [abs_of_nonneg he', abs_of_nonpos (sub_nonpos.mpr hd), show
        g (N + b) + -(g (N + b) - g N) = g N by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) hp
        (by simpa using rpow_le_rpow_of_exponent_le hN1 hs)
  | succ j ih =>
    simp only [weight_succ (by linarith : 0 < s) hh, Complex.ofReal_sub, sub_mul,
      sum_sub_distrib]
    refine (norm_sub_le ..).trans ((add_le_add (ih hs) (ih (by linarith : 1 ≤ s + h))).trans ?_)
    rw [pow_succ]
    exact le_of_eq (by ring)

omit [NeZero q] in
private lemma initial_sum (χ : DirichletCharacter ℂ q) (hs : 1 ≤ s) (hh : 0 ≤ h)
    (k j N : ℕ) :
    ‖∑ n ∈ range N, (weight s h j n : ℂ) * ((log n : ℝ) ^ k * χ n)‖ ≤
      h ^ j * log N ^ (k + j) * (1 + log N) := by
  have hL := log_natCast_nonneg N
  refine le_trans (b := h ^ j * log N ^ (k + j) * ∑ n ∈ range N, (n : ℝ)⁻¹)
    ?_ (mul_le_mul_of_nonneg_left (sum_inv_range_le _) (by positivity))
  rw [mul_sum]
  apply norm_sum_le_of_le
  intro n hn
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [weight_zero (by linarith : 0 < s)]
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hp := log_natCast_nonneg n
  have hl := log_le_log (by positivity : 0 < (n : ℝ))
    (by exact_mod_cast (mem_range.mp hn).le : (n : ℝ) ≤ N)
  have ht : 0 ≤ 1 - (n : ℝ) ^ (-h) := by
    have h1 := rpow_le_rpow_of_exponent_le hn1 (neg_nonpos.mpr hh)
    rwa [rpow_zero, ← sub_nonneg] at h1
  have ht' : 1 - (n : ℝ) ^ (-h) ≤ h * log N := by
    rw [Real.rpow_def_of_pos (by positivity)]
    nlinarith [add_one_le_exp (log n * -h)]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (weight_bounds s hh j n).1, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hp, weight]
  calc
    _ ≤ (h * log N) ^ j / n * (log N ^ k * 1) := by
      have hn' : (n : ℝ) ≤ (n : ℝ) ^ s := by simpa using rpow_le_rpow_of_exponent_le hn1 hs
      gcongr
      exact χ.norm_le_one _
    _ = _ := by rw [mul_pow, pow_add]; ring


private lemma choose_cutoff (m j k : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∃ N : ℕ, exp k ≤ N ∧ X ^ (512 + m * j) ≤ N ∧
      log N ^ (k + j) * (1 + log N) + 2 ^ j * log N ^ k ≤ X := by
  let b := 512 + m * j
  let c : ℝ := ↑(b + 1)
  have ho := (((isLittleO_pow_log_id_atTop (n := k + j)).const_mul_left (c ^ (k + j))).add
    ((isLittleO_pow_log_id_atTop (n := k + j + 1)).const_mul_left (c ^ (k + j + 1)))).add
    ((isLittleO_pow_log_id_atTop (n := k)).const_mul_left ((2 : ℝ) ^ j * c ^ k))
  filter_upwards [eventually_ge_atTop (2 : ℝ), ho.bound one_pos,
    (tendsto_pow_atTop (by dsimp [b]; omega : b ≠ 0)).eventually
      (eventually_ge_atTop (exp k))] with X hx h H
  have hx' : 1 ≤ X := by linarith
  let N := ⌈X ^ b⌉₊
  have hN : X ^ b ≤ (N : ℝ) := Nat.le_ceil _
  have hL : log N ≤ c * log X := by
    rw [show c * log X = log (X ^ (b + 1)) from (log_pow ..).symm]
    have hx1 : 1 ≤ X ^ b := one_le_pow₀ hx'
    apply log_le_log (by linarith)
    rw [pow_succ]
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ X ^ b)).le.trans (by nlinarith)
  refine ⟨N, le_trans H hN, hN, ?_⟩
  have hl := log_natCast_nonneg N
  calc
    _ ≤ (c * log X) ^ (k + j) * (1 + c * log X) + 2 ^ j * (c * log X) ^ k := by
      have := hl.trans hL
      gcongr
    _ ≤ X := by
      simp only [id, one_mul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < X)] at h
      refine le_trans ?_ ((le_abs_self _).trans h)
      exact le_of_eq (by rw [pow_succ, pow_succ (log X), mul_pow, mul_pow]; ring)

/-- For fixed natural `j, k, m` and sufficiently large real `X`, all nonprincipal characters
modulo any positive `q ≤ X^512` have moments of order `j` with `k` logarithmic factors bounded
by `X (X^m)^(-j)` at every `s > 1`, for steps between zero and `1 / X^m`. The tail estimate
uses `DirichletCharacter.norm_sum_monotone_weights`. -/
public theorem periodic_moment_bound (m j k : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      (q : ℝ) ≤ X ^ 512 → ∀ {s h : ℝ}, 1 < s → 0 ≤ h → h ≤ (X ^ m)⁻¹ →
        ‖moment (fun n => (log n : ℝ) ^ k * χ n) s h j‖ ≤ X * ((X ^ m)⁻¹) ^ j := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), choose_cutoff m j k] with X hX hc
  obtain ⟨N, hn, hN, hb⟩ := hc
  intro q inst χ hχ hq s h hs hh hh'
  have ha : LSeriesSummable (fun n : ℕ => (log n : ℝ) ^ k * χ n) s := by
    have he : (fun n : ℕ => (log n : ℝ) ^ k * χ n) =
        LSeries.logMul^[k] (fun n : ℕ => χ n) := by
      clear hb hN hn
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ← ih]
        ext1 n
        simp [LSeries.logMul, pow_succ', mul_assoc]
    rw [he]
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    rw [LSeries.abscissaOfAbsConv_logPowMul, DirichletCharacter.abscissaOfAbsConv_eq_one
      (NeZero.ne q), Complex.ofReal_re]
    exact_mod_cast hs
  have hlim := (summable_weight (by linarith : 0 < s) hh j ha).hasSum.tendsto_sum_nat
  apply le_of_tendsto hlim.norm
  filter_upwards [eventually_ge_atTop N] with b hNb
  rw [← sum_range_add_sum_Ico _ hNb]
  refine (norm_add_le ..).trans ((add_le_add (initial_sum χ hs.le hh k j N)
    (tail_sum hχ hs.le hh k j hn b)).trans ?_)
  have hl := log_natCast_nonneg N
  have hp := (exp_pos _).trans_le hn
  have hdiv : q / (N : ℝ) ≤ ((X ^ m)⁻¹) ^ j := by
    rw [inv_pow, ← pow_mul, ← one_div, div_le_div_iff₀ hp (by positivity), one_mul]
    rw [pow_add] at hN
    exact (mul_le_mul_of_nonneg_right hq (by positivity)).trans hN
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [add_mul, show (2 : ℝ) ^ j * q * (log N ^ k / N) = 2 ^ j * log N ^ k * (q / (N : ℝ))
    by ring]
  apply add_le_add
  · rw [mul_assoc, mul_comm (h ^ j)]
    gcongr
  · gcongr

end

end MathlibExt.Combinatorics.PrimeWalk
