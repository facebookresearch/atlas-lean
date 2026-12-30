/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GcdSumMoments.High.AlternatingTail
import MathlibExt.NumberTheory.GcdSumMoments.High.DyadicBlocks
import Mathlib.Analysis.MeanInequalities

/-!
# High moments of the zeta function to the right of the critical line

For an integer `p ≥ 16` and `0 < b < 1` with `p(1-b) = 24/7`, there exists `A > 0` such
that the moment of order `p` on `[U/2,U]` at real part `b` is at most
`A U (1 + log U)^(p+71)` for every `U ≥ 1`. Sum the alternating blocks through a power
of two above four times the height.
-/

namespace MetaMathlibExt

open Finset Real MeasureTheory
open Complex (I)

noncomputable section

private def block (b : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  ‖∑ n ∈ Ico (2 ^ i) (2 * 2 ^ i),
    LSeries.term (fun m => (-1 : ℂ) ^ m) (b + t * I) n‖

private lemma continuous_block (b : ℝ) (i : ℕ) : Continuous (block b i) := by
  apply Continuous.norm
  apply continuous_finsetSum
  intro n hn
  have hn₀ : 0 < n := (by positivity : 0 < 2 ^ i).trans_le (mem_Ico.mp hn).1
  simp_rw [LSeries.term_of_ne_zero hn₀.ne', div_eq_mul_inv, ← Complex.cpow_neg,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hn₀.ne' : (n : ℂ) ≠ 0)]
  fun_prop

private lemma sum_blocks (v : ℕ → ℂ) (k : ℕ) :
    ∑ n ∈ Ico 1 (2 ^ k), v n =
      ∑ i ∈ range k, ∑ n ∈ Ico (2 ^ i) (2 * 2 ^ i), v n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← ih, pow_succ', sum_Ico_consecutive v
      (by exact one_le_pow₀ (by decide)) (by omega)]

private lemma add_sum_pow {p : ℕ} (hp : 1 ≤ p) {C : ℝ} (hc : 0 ≤ C)
    (N : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (C + ∑ i ∈ range N, f i) ^ p ≤
      ((N : ℝ) + 1) ^ (p - 1) * (C ^ p + ∑ i ∈ range N, f i ^ p) := by
  let g (n : ℕ) : ℝ := Nat.casesOn n C f
  have hg (i : ℕ) (_ : i ∈ range (N + 1)) : 0 ≤ g i := by
    cases i with
    | zero => exact hc
    | succ i => exact hf i
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (range (N + 1))
    (by exact_mod_cast hp : 1 ≤ (p : ℝ)) hg
  rw [show (p : ℝ) - 1 = ↑(p - 1) by rw [Nat.cast_sub hp, Nat.cast_one]] at h
  simp only [Real.rpow_natCast, card_range, Nat.cast_add, Nat.cast_one,
    sum_range_succ'] at h
  rw [add_comm C, add_comm (C ^ p)]
  exact h

private lemma count_blocks {U : ℝ} (hu : 1 ≤ U) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ 4 * U) :
    (n : ℝ) + 1 + 1 ≤ 8 * (1 + log U) := by
  have hp := zero_lt_one.trans_le hu
  have h := Real.log_le_log (by positivity) hn
  rw [Real.log_pow, Real.log_mul (by norm_num) hp.ne'] at h
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h₂
  have hl : 1 / 2 ≤ log 2 := by linarith
  linarith [log_nonneg hu, Real.log_le_sub_one_of_pos (by norm_num : 0 < (4 : ℝ)),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)]

private lemma norm_zeta_le_blocks {b t C : ℝ}
    (hc : ∀ {b t : ℝ}, 0 < b → b < 1 → 0 < t → ∀ {M : ℕ}, 4 * t ≤ M →
      (2 ^ (1 - b) - 1) * ‖riemannZeta (b + t * I)‖ ≤
        C + ‖∑ n ∈ Ico 1 M, LSeries.term (fun m => (-1 : ℂ) ^ m) (b + t * I) n‖)
    (hb : 0 < b) (hb' : b < 1) (ht : 0 < t) {N : ℕ} (hn : 4 * t ≤ (2 : ℝ) ^ N) :
    (2 ^ (1 - b) - 1) * ‖riemannZeta (b + t * I)‖ ≤ C + ∑ i ∈ range N, block b i t := by
  have h := hc hb hb' ht (M := 2 ^ N) (by exact_mod_cast hn)
  rw [sum_blocks] at h
  exact h.trans (add_le_add_right (norm_sum_le _ _) _)

private lemma absorb_count {a C D U : ℝ} {p : ℕ} (hp : 1 ≤ p) (hu : 1 ≤ U)
    (ha : 0 ≤ a) (ha' : a + 1 ≤ 8 * (1 + log U)) (hc : 0 < C) (hd : 0 < D) :
    (a + 1) ^ (p - 1) * ((U - U / 2) * C ^ p + a * (D * U * (1 + log U) ^ 71)) ≤
      8 ^ p * (C ^ p + D) * U * (1 + log U) ^ (p + 71) := by
  have hu₀ := zero_lt_one.trans_le hu
  have hl := log_nonneg hu
  have h₁ : 1 ≤ (1 + log U) ^ 71 := one_le_pow₀ (le_add_of_nonneg_right hl)
  calc
    _ ≤ (a + 1) ^ (p - 1) *
        ((a + 1) * ((C ^ p + D) * U * (1 + log U) ^ 71)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h : (U - U / 2) * C ^ p ≤ C ^ p * U * (1 + log U) ^ 71 := by
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_left (by linarith : U - U / 2 ≤ U) (by positivity)).trans
          (le_mul_of_one_le_right (by positivity) h₁)
      linarith only [h, show 0 ≤ a * C ^ p * U * (1 + log U) ^ 71 by positivity,
        show 0 ≤ D * U * (1 + log U) ^ 71 by positivity]
    _ = (a + 1) ^ p * ((C ^ p + D) * U * (1 + log U) ^ 71) := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp]
    _ ≤ (8 * (1 + log U)) ^ p * ((C ^ p + D) * U * (1 + log U) ^ 71) := by gcongr
    _ = _ := by rw [mul_pow, pow_add]; ring

/-- **Dyadic high moments of zeta.** Let $p≥16$ be an integer and $0<b<1$ with
$p(1-b)=24/7$. There exists $A>0$ such that for every $U≥1$ the integral of
$|\zeta(b+it)|^p$ from $U/2$ to $U$ is at most $A U(1+\log U)^{p+71}$. -/
public theorem integral_riemannZeta_high_moment_le {p : ℕ} (hp : 16 ≤ p)
    {b : ℝ} (hb : 0 < b) (hb' : b < 1) (hbp : (1 - b) * p = 24 / 7) :
    ∃ A : ℝ, 0 < A ∧ ∀ U : ℝ, 1 ≤ U →
      (∫ t in U / 2..U, ‖riemannZeta (b + t * I)‖ ^ p) ≤
        A * U * (1 + log U) ^ (p + 71) := by
  obtain ⟨C, hc, hC⟩ := exists_alternating_zeta_truncation
  obtain ⟨D, hd, hD⟩ := integral_alternating_block_le
  let F : ℝ := 2 ^ (1 - b) - 1
  have hf : 0 < F := sub_pos.mpr (Real.one_lt_rpow (by norm_num) (sub_pos.mpr hb'))
  refine ⟨8 ^ p * (C ^ p + D) / F ^ p, by positivity, fun U hu => ?_⟩
  have hu₀ := zero_lt_one.trans_le hu
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (by linarith : 1 ≤ 4 * U) (by norm_num : (1 : ℝ) < 2)
  let N := n + 1
  have hN : (N : ℝ) + 1 ≤ 8 * (1 + log U) := by
    unfold N
    push_cast
    exact count_blocks hu hn
  have hv (i : ℕ) : Continuous fun t => block b i t ^ p := (continuous_block b i).pow _
  have hz : Continuous fun t : ℝ => riemannZeta (b + t * I) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hne : (b : ℂ) + t * I ≠ 1 := by
      intro h
      have : b = 1 := by simpa using congrArg Complex.re h
      linarith
    exact (differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun x : ℝ => b + x * I) (by fun_prop)
  have hsum : (∫ t in U / 2..U, ∑ i ∈ range N, block b i t ^ p) ≤
      N * (D * U * (1 + log U) ^ 71) := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => (hv i).intervalIntegrable _ _)]
    trans ∑ _i ∈ range N, D * U * (1 + log U) ^ 71
    swap
    · simp
    refine sum_le_sum fun i hi => ?_
    have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    exact hD hu (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)) (n := i)) (by
      push_cast
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi').trans hn) hb.le hp hbp
  have hv' : Continuous fun t => ∑ i ∈ range N, block b i t ^ p :=
    continuous_finsetSum _ (fun i _ => hv i)
  have hm : (∫ t in U / 2..U, F ^ p * ‖riemannZeta (b + t * I)‖ ^ p) ≤
      ∫ t in U / 2..U, ((N : ℝ) + 1) ^ (p - 1) * (C ^ p + ∑ i ∈ range N, block b i t ^ p) := by
    apply intervalIntegral.integral_mono_on (by linarith)
      ((continuous_const.mul (hz.norm.pow _)).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_const.add hv')).intervalIntegrable _ _)
    intro t ht
    have ha := norm_zeta_le_blocks hC hb hb' (by linarith [ht.1] : 0 < t)
      (N := N) (by unfold N; linarith [ht.2])
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply]
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) ha p).trans
      (add_sum_pow (by omega) hc.le N (fun i => block b i t) (fun i => norm_nonneg _))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hv'.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul] at hm
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (F ^ p)]
  exact hm.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hsum _) (by positivity)).trans
    (absorb_count (by omega) hu (Nat.cast_nonneg _) hN hc hd))

end

end MetaMathlibExt
