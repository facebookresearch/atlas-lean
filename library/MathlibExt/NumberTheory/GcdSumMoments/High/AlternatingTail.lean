/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Analysis.Ramanujan.Part1Ch7Entry2Faulhaber
import MathlibExt.NumberTheory.GcdSumMoments.High.DyadicBlocks
import MathlibExt.NumberTheory.KusminLandau
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Truncating the alternating Dirichlet series

Let `0 < b < 1`, `t > 0`, and let `M` be an integer with `M ≥ 4t`. From `M` on, the phase
increments lie between one quarter and three quarters of a turn. There is an absolute
constant `C > 0` such that the modulus of the alternating sum up to but excluding `M`,
plus `C`, bounds `(2^(1-b) - 1) |ζ(b+it)|` from above.
-/

namespace MetaMathlibExt

open Real Finset Filter
open Complex (I)
open MathlibExt.Analysis.Ramanujan.Part1Ch7.Entry2Faulhaber

private lemma neg_eta_sum (s : ℂ) (N : ℕ) :
    -chapter7EtaPartialSum s N =
      ∑ n ∈ Ico 1 (N + 1), LSeries.term (fun m => (-1 : ℂ) ^ m) s n := by
  rw [chapter7EtaPartialSum, ← sum_neg_distrib, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.add_comm 1, LSeries.term_of_ne_zero (Nat.succ_ne_zero j), pow_succ, mul_neg_one,
    neg_div]
  rfl

private lemma alternating_tail {M : ℕ} {t : ℝ} (ht : 0 < t) (hm : 4 * t ≤ M) (B : ℕ) :
    ‖∑ n ∈ Ico M B, (-1 : ℂ) ^ n * Complex.exp (-(log n : ℂ) * I * t)‖ ≤
      1 + |cot (π * (1 / 4) / 2)| := by
  have hm₀ : 0 < (M : ℝ) := by linarith
  have hp : 1 < π := by linarith [Real.pi_gt_three]
  let f (j : ℕ) := ((M : ℝ) + j) / 2 - t / (2 * π) * log (M + j : ℝ)
  have hd (j : ℕ) : f (j + 1) - f j = 1 / 2 - t / (2 * π) * log (1 + 1 / (M + j : ℝ)) := by
    unfold f
    push_cast
    rw [show 1 + 1 / (M + j : ℝ) = (M + (j + 1)) / (M + j : ℝ) by field_simp; ring,
      Real.log_div (by positivity) (by positivity)]
    ring
  have he (j : ℕ) :
      (-1 : ℂ) ^ (M + j) * Complex.exp (-(log (M + j : ℕ) : ℂ) * I * t) =
        Complex.exp (2 * π * I * (f j : ℂ)) := by
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, ← Complex.exp_add]
    unfold f
    push_cast
    congr 1
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    field_simp
    ring
  rw [sum_Ico_eq_sum_range]
  simp_rw [he]
  cases B - M with
  | zero => rw [sum_range_zero, norm_zero]; positivity
  | succ n =>
    refine le_trans ?_ ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
    apply Real.kusmin_landau (by norm_num) (by norm_num)
    · intro i _ j _ hij
      simp only [hd]
      gcongr
    intro j _
    rw [hd]
    have hs := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (M + j : ℝ))
    have hv := Real.log_nonneg (le_add_of_nonneg_right
      (by positivity : 0 ≤ 1 / (M + j : ℝ)) : 1 ≤ 1 + 1 / (M + j : ℝ))
    have hu : t / (2 * π) * log (1 + 1 / (M + j : ℝ)) ≤ 1 / 4 := by
      apply (mul_le_mul_of_nonneg_left
        (show log (1 + 1 / (M + j : ℝ)) ≤ 1 / (M + j : ℝ) by linarith)
        (by positivity : 0 ≤ t / (2 * π))).trans
      field_simp
      nlinarith [show (0 : ℝ) ≤ j by positivity]
    exact ⟨by linarith, by linarith [mul_nonneg (show 0 ≤ t / (2 * π) by positivity) hv]⟩

/-- **Truncation on a vertical line in the critical strip.** There is an absolute
constant $C>0$ such that for $0<b<1$, $t>0$ and integers $M≥4t$,
$(2^{1-b}-1)|\zeta(b+it)|$ is at most $C$ plus the modulus of the sum of
$(-1)^n n^{-b-it}$ for $1≤n<M$. -/
public theorem exists_alternating_zeta_truncation :
    ∃ C : ℝ, 0 < C ∧ ∀ {b t : ℝ}, 0 < b → b < 1 → 0 < t → ∀ {M : ℕ}, 4 * t ≤ M →
      (2 ^ (1 - b) - 1) * ‖riemannZeta (b + t * I)‖ ≤
        C + ‖∑ n ∈ Ico 1 M, LSeries.term (fun m => (-1 : ℂ) ^ m) (b + t * I) n‖ := by
  let C := 1 + |cot (π * (1 / 4) / 2)|
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C, hc, fun {b t} hb hb' ht {M} hm => ?_⟩
  have hm₁ : 1 ≤ M := by exact_mod_cast (by linarith : (0 : ℝ) < M)
  let s : ℂ := b + t * I
  let a := LSeries.term (fun m => (-1 : ℂ) ^ m) s
  have hs : s.re = b := by simp [s]
  have hs₁ : s ≠ 1 := by intro h; rw [h, Complex.one_re] at hs; linarith
  have h := (ramanujan_part1_ch7_entry2_faulhaber.1 s (by rwa [hs])).neg
  rw [chapter7Eta, ite_eq_right hs₁, ← neg_mul, neg_sub] at h
  have he : ‖((2 : ℂ) ^ (1 - s) - 1) * riemannZeta s - ∑ n ∈ Ico 1 M, a n‖ ≤ C := by
    apply le_of_tendsto (h.sub_const _).norm
    filter_upwards [eventually_ge_atTop M] with N hN
    change ‖-chapter7EtaPartialSum s N - ∑ n ∈ Ico 1 M, a n‖ ≤ C
    rw [neg_eta_sum, ← sum_Ico_consecutive a hm₁ (by omega : M ≤ N + 1),
      add_sub_cancel_left]
    obtain ⟨k, _, hk⟩ := exists_alternating_partial_sum hm₁ (by omega : M ≤ N + 1) hb.le t
    exact hk.trans ((mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm₁) (by linarith))).trans
        (alternating_tail ht hm k))
  have hp : 2 ^ (1 - b) - 1 ≤ ‖(2 : ℂ) ^ (1 - s) - 1‖ := by
    have hp := norm_sub_norm_le ((2 : ℂ) ^ (1 - s)) 1
    have hn := Complex.norm_natCast_cpow_of_pos (by decide : 0 < 2) (1 - s)
    push_cast at hn
    rw [hn, norm_one, Complex.sub_re, Complex.one_re, hs] at hp
    exact hp
  apply (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
  rw [← norm_mul]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left he _)

end MetaMathlibExt
