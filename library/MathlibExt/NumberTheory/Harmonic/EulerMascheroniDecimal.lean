/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rational bounds on the Euler–Mascheroni constant

For `n ≥ 1`, `0 < H_n - log(n + 1/2) - γ < 7/(24(2n + 1)(2n + 3))`
(`Real.harmonic_sub_log_add_half_sub_eulerMascheroniConstant_mem_Ioo`), and hence
`0.5772 < γ < 0.5773` (`Real.eulerMascheroniConstant_mem_Ioo_decimal`).

## Proof

With `a_n = H_n - log(n + 1/2)` and `x = 1/(2n + 2)`, `a_n - a_{n+1} = log((1 + x)/(1 - x)) - 2x`,
which by Mathlib's `Real.hasSum_log_sub_log_of_abs_lt_one` lies strictly between `0` and
`(2/3) x³/(1 - x²) = 2/(3(2n + 1)(2n + 2)(2n + 3))`. So `a_n` decreases strictly, and
`a_n - T_n`, `T_n = 7/(24(2n + 1)(2n + 3))`, increases strictly for `n ≥ 1`
(`T_n - T_{n+1} ≥ 2/(3(2n + 1)(2n + 2)(2n + 3))`); both tend to `γ`
(`Real.tendsto_harmonic_sub_log`). At `n = 121`, `log(243/2) = 5 log 3 - log 2`, and Mathlib's
`Real.log_three_gt_d9`, `Real.log_two_lt_d9` (and the reverse bounds) give the decimals.
-/

@[expose] public section

namespace Real

open Filter Topology

namespace EulerMascheroniDecimal

-- `a_n = H_n - log(n + 1/2)`.
private noncomputable def a (n : ℕ) : ℝ := harmonic n - log (n + 1 / 2)

-- `T_n = 7/(24(2n + 1)(2n + 3))`.
private noncomputable def T (n : ℕ) : ℝ := 7 / (24 * (2 * n + 1) * (2 * n + 3))

-- `0 < a_n - a_{n+1} < 2/(3(2n + 1)(2n + 2)(2n + 3))`.
private theorem a_sub_a_succ (n : ℕ) :
    0 < a n - a (n + 1) ∧ a n - a (n + 1) < 2 / (3 * (2 * n + 1) * (2 * n + 2) * (2 * n + 3)) := by
  set x : ℝ := 1 / (2 * n + 2) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by
    rw [hx]; exact (div_lt_one (by positivity)).2 (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hdiff : a n - a (n + 1) = (log (1 + x) - log (1 - x)) - 2 * x := by
    have h1 : ((n : ℝ) + 1) + 1 / 2 = (n + 1) * (1 + x) := by rw [hx]; field_simp
    have h2 : (n : ℝ) + 1 / 2 = (n + 1) * (1 - x) := by rw [hx]; field_simp; ring
    have hpx : 0 < 1 - x := by linarith
    have h2x : 2 * x = ((n : ℝ) + 1)⁻¹ := by rw [hx]; field_simp
    simp only [a, harmonic_succ]
    push_cast
    rw [h1, h2, log_mul (x := (n : ℝ) + 1) (y := 1 + x) (by positivity) (by positivity),
      log_mul (x := (n : ℝ) + 1) (y := 1 - x) (by positivity) hpx.ne']
    linear_combination h2x
  have hs := hasSum_log_sub_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, hx1⟩)
  have hs1 := (hasSum_nat_add_iff' 1).2 hs
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, div_one, pow_one,
    mul_one] at hs1
  have hg : HasSum (fun k : ℕ => 2 / 3 * x ^ 3 * (x ^ 2) ^ k) (2 / 3 * x ^ 3 * (1 - x ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _
  have hle : ∀ k : ℕ, 2 * (1 / (2 * ((k + 1 : ℕ) : ℝ) + 1)) * x ^ (2 * (k + 1) + 1) ≤
      2 / 3 * x ^ 3 * (x ^ 2) ^ k := fun k => by
    have hc : 2 * (1 / (2 * ((k + 1 : ℕ) : ℝ) + 1)) ≤ 2 / 3 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    rw [show x ^ (2 * (k + 1) + 1) = x ^ 3 * (x ^ 2) ^ k by ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity)
  have hlt1 : 2 * (1 / (2 * ((1 + 1 : ℕ) : ℝ) + 1)) * x ^ (2 * (1 + 1) + 1) <
      2 / 3 * x ^ 3 * (x ^ 2) ^ 1 := by
    rw [show x ^ (2 * (1 + 1) + 1) = x ^ 3 * (x ^ 2) ^ 1 by ring, ← mul_assoc]
    refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ?_ (by positivity)) (by positivity)
    norm_num
  have hpos : (0 : ℝ) < 2 * (1 / (2 * ((0 + 1 : ℕ) : ℝ) + 1)) * x ^ (2 * (0 + 1) + 1) := by
    positivity
  refine ⟨?_, ?_⟩
  · rw [hdiff]
    exact hasSum_lt (f := fun _ : ℕ => (0 : ℝ))
      (g := fun k : ℕ => 2 * (1 / (2 * ((k + 1 : ℕ) : ℝ) + 1)) * x ^ (2 * (k + 1) + 1)) (i := 0)
      (fun k => by simp only; positivity) hpos hasSum_zero hs1
  · rw [hdiff]
    refine (hasSum_lt hle hlt1 hs1 hg).trans_eq ?_
    have h1x : 1 - x ^ 2 = (2 * n + 1) * (2 * n + 3) / (2 * n + 2) ^ 2 := by
      rw [hx]; field_simp; ring
    rw [h1x, hx]
    field_simp

-- `T_n - T_{n+1} ≥ 2/(3(2n + 1)(2n + 2)(2n + 3))` for `n ≥ 1`.
private theorem T_sub_T_succ {n : ℕ} (hn : 1 ≤ n) :
    2 / (3 * (2 * n + 1) * (2 * n + 2) * (2 * n + 3)) ≤ T n - T (n + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [T]
  push_cast
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 24 * (2 * n + 1))
    (sq_nonneg (2 * (n : ℝ) + 3))) (by linarith : (0 : ℝ) ≤ 72 * n - 72)]

private theorem tendsto_a : Tendsto a atTop (𝓝 eulerMascheroniConstant) := by
  have h : Tendsto (fun n : ℕ => log (n + 1 / 2) - log n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => log (1 + 1 / 2 / (n : ℝ))) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_div_atTop_nhds_zero_nat (1 / 2))).log (by norm_num)
      rwa [add_zero, log_one] at this
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← log_div (by positivity) hn'.ne']
    congr 1
    field_simp
  have := tendsto_harmonic_sub_log.sub h
  simp only [sub_zero] at this
  refine this.congr fun n => ?_
  simp only [a]
  ring

private theorem tendsto_T : Tendsto T atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 24 * (2 * (n : ℝ) + 1) * (2 * n + 3)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  exact h.const_div_atTop 7 |>.congr fun n => rfl

end EulerMascheroniDecimal

open EulerMascheroniDecimal

/-- **Rational bounds on the Euler–Mascheroni constant.** For every natural number `n ≥ 1`, with
`H_n = ∑_{k=1}^n 1/k` the harmonic number and `γ` the Euler–Mascheroni constant,
$$0 < H_n - \log\bigl(n + \tfrac12\bigr) - \gamma < \frac{7}{24(2n + 1)(2n + 3)}.$$ -/
theorem harmonic_sub_log_add_half_sub_eulerMascheroniConstant_mem_Ioo {n : ℕ} (hn : 1 ≤ n) :
    0 < harmonic n - log (n + 1 / 2) - eulerMascheroniConstant ∧
      harmonic n - log (n + 1 / 2) - eulerMascheroniConstant <
        7 / (24 * (2 * n + 1) * (2 * n + 3)) := by
  have hanti : StrictAnti a := strictAnti_nat_of_succ_lt fun m => by
    linarith [(a_sub_a_succ m).1]
  have hmono : StrictMono fun m : ℕ => a (m + 1) - T (m + 1) :=
    strictMono_nat_of_lt_succ fun m => by
    have h1 := (a_sub_a_succ (m + 1)).2
    have h2 := T_sub_T_succ (n := m + 1) (by omega)
    push_cast at h1 h2 ⊢
    linarith
  have hlim : Tendsto (fun m : ℕ => a (m + 1) - T (m + 1)) atTop (𝓝 eulerMascheroniConstant) := by
    have := (tendsto_a.sub tendsto_T).comp (tendsto_add_atTop_nat 1)
    rw [sub_zero] at this
    exact this
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · have h := hanti.antitone.le_of_tendsto tendsto_a (m + 2)
    have h' := hanti (show m + 1 < m + 2 by omega)
    simp only [a] at h h'
    linarith
  · have h := hmono.monotone.ge_of_tendsto hlim (m + 1)
    have h' := hmono (show m < m + 1 by omega)
    simp only [a, T] at h h'
    push_cast at h h' ⊢
    linarith

/-- **The Euler–Mascheroni constant to four decimals.** `0.5772 < γ < 0.5773`. -/
theorem eulerMascheroniConstant_mem_Ioo_decimal :
    0.5772 < eulerMascheroniConstant ∧ eulerMascheroniConstant < 0.5773 := by
  obtain ⟨h1, h2⟩ := harmonic_sub_log_add_half_sub_eulerMascheroniConstant_mem_Ioo
    (n := 121) (by norm_num)
  have hH : (harmonic 121 : ℝ) = 2261572258727401391022743318199170893419670823437901 /
      420590743023540522185944856832763355670515675214144 := by
    rw [show (2261572258727401391022743318199170893419670823437901 /
      420590743023540522185944856832763355670515675214144 : ℝ) =
      ((2261572258727401391022743318199170893419670823437901 /
        420590743023540522185944856832763355670515675214144 : ℚ) : ℝ) by push_cast; rfl]
    congr 1
    simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hlog : log ((121 : ℕ) + 1 / 2 : ℝ) = 5 * log 3 - log 2 := by
    rw [show ((121 : ℕ) + 1 / 2 : ℝ) = 3 ^ 5 / 2 by norm_num, log_div (by norm_num) (by norm_num),
      log_pow]
    norm_num
  rw [hH, hlog] at h1 h2
  have l3 := log_three_gt_d9
  have l3' := log_three_lt_d9
  have l2 := log_two_gt_d9
  have l2' := log_two_lt_d9
  norm_num at h1 h2 l3 l3' l2 l2' ⊢
  constructor <;> linarith

end Real
