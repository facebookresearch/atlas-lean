/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal.LevelTwoForms

/-!
# Truncated expansions at the cusp

With `q = exp(2 π i τ)`, the Eisenstein series `E₂`, `E₄`, `E₆` agree with the first four terms of
their expansions in `q` up to an explicit multiple of `|q|⁴` when `|q| ≤ 1 / 20`. With
`r = exp(π i τ)`, the two forms of level two agree with the terms of order at most three of their
expansions in `r` up to an explicit multiple of `|r|⁴` when `|r| ≤ 1 / 20`.
-/

open UpperHalfPlane hiding I
open Complex ModularForm EisensteinSeries
open scoped ArithmeticFunction.sigma Real

namespace MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal

@[expose] public section

-- The function `exp(π i τ)`.
noncomputable def nome (τ : ℍ) : ℂ := cexp (π * I * τ)

end

public section

variable {τ : ℍ}

-- The absolute value of `exp(π i τ)`.
lemma norm_nome (τ : ℍ) : ‖nome τ‖ = rexp (-(π * τ.im)) := by simp [nome, Complex.norm_exp]

-- The function `exp(π i τ)` has no zeros.
lemma nome_ne_zero (τ : ℍ) : nome τ ≠ 0 := Complex.exp_ne_zero _

private lemma norm_sub_sum_le {c : ℕ → ℂ} {x f : ℂ} (h : HasSum (fun m ↦ c m * x ^ m) f) (N : ℕ)
    {B : ℝ} (hc : ∀ m, ‖c (m + N)‖ ≤ B * 4 ^ m) (hx : ‖x‖ ≤ 1 / 20) :
    ‖f - ∑ i ∈ Finset.range N, c i * x ^ i‖ ≤ 5 / 4 * B * ‖x‖ ^ N := by
  have h1 := (hasSum_nat_add_iff' N).mpr h
  have hg : 4 * ‖x‖ < 1 := by linarith
  have h2 := (hasSum_geometric_of_lt_one (by positivity) hg).mul_left (B * ‖x‖ ^ N)
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hc 0)
  refine (h1.norm_le_of_bounded h2 fun m ↦ ?_).trans ?_
  · rw [norm_mul, norm_pow, pow_add]
    calc ‖c (m + N)‖ * (‖x‖ ^ m * ‖x‖ ^ N) ≤ B * 4 ^ m * (‖x‖ ^ m * ‖x‖ ^ N) := by
          gcongr; exact hc m
      _ = B * ‖x‖ ^ N * (4 * ‖x‖) ^ m := by rw [mul_pow]; ring
  · have h3 : (1 - 4 * ‖x‖)⁻¹ ≤ 5 / 4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    calc _ ≤ B * ‖x‖ ^ N * (5 / 4) := by gcongr
      _ = _ := by ring

private lemma add_four_pow_six_le (m : ℕ) : ((m : ℝ) + 4) ^ 6 ≤ 4096 * 4 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h : (0 : ℝ) ≤ 3 * (m : ℝ) ^ 6 + 66 * m ^ 5 + 585 * m ^ 4 + 2620 * m ^ 3 + 5985 * m ^ 2 +
      5826 * m + 759 := by positivity
    push_cast
    rw [pow_succ (4 : ℝ) m]
    nlinarith

private lemma add_four_pow_le (m : ℕ) {k : ℕ} (hk : k ≤ 6) :
    ((m : ℝ) + 4) ^ k ≤ 4 ^ k * 4 ^ m := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
  have h1 := add_four_pow_six_le m
  have h2 : (4 : ℝ) ^ j ≤ ((m : ℝ) + 4) ^ j := by gcongr; simp
  rw [hj, pow_add, show (4096 : ℝ) = 4 ^ k * 4 ^ j by rw [← pow_add, ← hj]; norm_num] at h1
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 4 ^ j by positivity)
  calc ((m : ℝ) + 4) ^ k * 4 ^ j ≤ ((m : ℝ) + 4) ^ k * ((m : ℝ) + 4) ^ j := by gcongr
    _ ≤ _ := h1.trans (le_of_eq (by ring))

private lemma sigma_le (m : ℕ) {k : ℕ} (hk : k + 1 ≤ 6) :
    (σ k (m + 4) : ℝ) ≤ 4 ^ (k + 1) * 4 ^ m := by
  refine le_trans ?_ (add_four_pow_le m hk)
  exact_mod_cast ArithmeticFunction.sigma_le_pow_succ k (m + 4)

private lemma sigma_one_le (m : ℕ) : (σ 1 (m + 1) : ℝ) ≤ 4 ^ m := by
  have h : ((m : ℝ) + 1) ^ 2 ≤ 4 ^ m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      push_cast
      rw [pow_succ (4 : ℝ) m]
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  refine le_trans ?_ h
  exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 1 (m + 1)

private lemma sigma_values : σ 1 2 = 3 ∧ σ 1 3 = 4 ∧ σ 3 2 = 9 ∧ σ 3 3 = 28 ∧ σ 5 2 = 33 ∧
    σ 5 3 = 244 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

-- The expansion of `E₂` in powers of `x = exp(2 π i τ)`.
lemma hasSum_E2 {x : ℂ} (hx : Function.Periodic.qParam 1 τ = x) :
    HasSum (fun m : ℕ ↦ (if m = 0 then 1 else -24 * σ 1 m : ℂ) * x ^ m) (E2 τ) := by
  have h := hasSum_qExpansion_E2 (z := τ)
  rw [← hx]
  convert! h using 4
  simp [Function.Periodic.qParam]

-- The expansion of the Eisenstein series of even weight `k ≥ 3` in powers of `x = exp(2 π i τ)`.
lemma hasSum_E {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) {x : ℂ}
    (hx : Function.Periodic.qParam 1 τ = x) :
    HasSum (fun m : ℕ ↦ (if m = 0 then 1 else -(2 * k / bernoulli k : ℂ) * σ (k - 1) m) * x ^ m)
      (E hk τ) := by
  have h := ModularForm.hasSum_qExpansion (h := 1) (E hk) one_pos one_mem_strictPeriods_SL τ
  simp only [E_qExpansion_coeff hk hk2] at h
  exact hx ▸ h

private lemma norm_E2_sub_one_le {x : ℂ} (hx : Function.Periodic.qParam 1 τ = x)
    (h : ‖x‖ ≤ 1 / 20) : ‖E2 τ - 1‖ ≤ 30 * ‖x‖ := by
  have := norm_sub_sum_le (hasSum_E2 hx) 1 (B := 24) (fun m ↦ ?_) h
  · simpa [show (5 / 4 * 24 : ℝ) = 30 by norm_num] using this
  · rw [ite_eq_right (Nat.succ_ne_zero m), norm_mul, norm_neg, Complex.norm_ofNat,
      Complex.norm_natCast]
    gcongr
    exact sigma_one_le m

-- If `x = exp(2 π i τ)` has absolute value at most `1 / 20`, then `E₂` agrees with the first four
-- terms of its expansion in `x` up to `480 |x|⁴`.
lemma norm_E2_sub_le {x : ℂ} (hx : Function.Periodic.qParam 1 τ = x) (h : ‖x‖ ≤ 1 / 20) :
    ‖E2 τ - (1 - 24 * x - 72 * x ^ 2 - 96 * x ^ 3)‖ ≤ 480 * ‖x‖ ^ 4 := by
  obtain ⟨h1, h2, -, -, -, -⟩ := sigma_values
  have := norm_sub_sum_le (hasSum_E2 hx) 4 (B := 24 * 4 ^ 2) (fun m ↦ ?_) h
  · convert this using 2
    · simp [Finset.sum_range_succ, h1, h2]
      ring
    · norm_num
  · rw [ite_eq_right (by omega), norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_natCast,
      mul_assoc]
    gcongr
    exact sigma_le m (by norm_num)

-- If `x = exp(2 π i τ)` has absolute value at most `1 / 20`, then `E₄` agrees with the first four
-- terms of its expansion in `x` up to `76800 |x|⁴`.
lemma norm_E4_sub_le {x : ℂ} (hx : Function.Periodic.qParam 1 τ = x) (h : ‖x‖ ≤ 1 / 20) :
    ‖E₄ τ - (1 + 240 * x + 2160 * x ^ 2 + 6720 * x ^ 3)‖ ≤ 76800 * ‖x‖ ^ 4 := by
  obtain ⟨-, -, h1, h2, -, -⟩ := sigma_values
  have hb : -(2 * (4 : ℕ) / bernoulli 4 : ℂ) = 240 := by
    norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]
  have hs := hasSum_E (k := 4) (by norm_num) ⟨2, rfl⟩ hx
  rw [hb] at hs
  have := norm_sub_sum_le hs 4 (B := 240 * 4 ^ 4) (fun m ↦ ?_) h
  · convert this using 2
    · simp [Finset.sum_range_succ, h1, h2]
      ring
    · norm_num
  · rw [ite_eq_right (by omega), norm_mul, Complex.norm_ofNat, Complex.norm_natCast, mul_assoc]
    gcongr
    exact sigma_le m (by norm_num)

-- If `x = exp(2 π i τ)` has absolute value at most `1 / 20`, then `E₆` agrees with the first four
-- terms of its expansion in `x` up to `2580480 |x|⁴`.
lemma norm_E6_sub_le {x : ℂ} (hx : Function.Periodic.qParam 1 τ = x) (h : ‖x‖ ≤ 1 / 20) :
    ‖E₆ τ - (1 - 504 * x - 16632 * x ^ 2 - 122976 * x ^ 3)‖ ≤ 2580480 * ‖x‖ ^ 4 := by
  obtain ⟨-, -, -, -, h1, h2⟩ := sigma_values
  have hb : -(2 * (6 : ℕ) / bernoulli 6 : ℂ) = -504 := by
    norm_num [show bernoulli 6 = 1 / 42 by decide +kernel]
  have hs := hasSum_E (k := 6) (by norm_num) ⟨3, rfl⟩ hx
  rw [hb] at hs
  have := norm_sub_sum_le hs 4 (B := 504 * 4 ^ 6) (fun m ↦ ?_) h
  · convert this using 2
    · simp [Finset.sum_range_succ, h1, h2]
      ring
    · norm_num
  · rw [ite_eq_right (by omega), norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_natCast,
      mul_assoc]
    gcongr
    exact sigma_le m (by norm_num)

private lemma qParam_of_two_mul {ω : ℍ} (n : ℕ) (h : (2 * ω : ℂ) = n * τ) :
    Function.Periodic.qParam 1 ω = nome τ ^ n :=
  calc cexp (2 * π * I * ω / (1 : ℝ)) = cexp (n * (π * I * τ)) :=
        congrArg cexp (by push_cast; linear_combination (π * I : ℂ) * h)
    _ = nome τ ^ n := Complex.exp_nat_mul _ n

-- The number `exp(2 π i τ)` is the square of `exp(π i τ)`.
lemma qParam_eq (τ : ℍ) : Function.Periodic.qParam 1 τ = nome τ ^ 2 :=
  qParam_of_two_mul 2 (by push_cast; rfl)

-- The value of `exp(2 π i τ)` at the point `τ / 2`.
lemma qParam_halve (τ : ℍ) : Function.Periodic.qParam 1 (halve τ) = nome τ := by
  simpa using qParam_of_two_mul (ω := halve τ) (τ := τ) 1 (by simp [halve]; ring)

-- The value of `exp(2 π i τ)` at the point `(τ + 1) / 2`.
lemma qParam_halveShift (τ : ℍ) : Function.Periodic.qParam 1 (halveShift τ) = -nome τ :=
  calc cexp (2 * π * I * halveShift τ / (1 : ℝ)) = cexp (π * I * τ + π * I) :=
        congrArg cexp (by simp [halveShift]; ring)
    _ = -nome τ := Complex.exp_add_pi_mul_I _

-- The value of `exp(2 π i τ)` at the point `2 τ`.
lemma qParam_double (τ : ℍ) : Function.Periodic.qParam 1 (double τ) = nome τ ^ 4 :=
  qParam_of_two_mul 4 (by simp [double]; ring)

-- If `r = exp(π i τ)` has absolute value at most `1 / 20`, then `formV` agrees with the terms of
-- order at most three of its expansion in `r` up to `320 |r|⁴`.
lemma norm_formV_sub_le (h : ‖nome τ‖ ≤ 1 / 20) :
    ‖formV τ - (16 * nome τ + 64 * nome τ ^ 3)‖ ≤ 320 * ‖nome τ‖ ^ 4 := by
  have h1 := norm_E2_sub_le (qParam_halve τ) h
  have h2 := norm_E2_sub_le (qParam_halveShift τ) (by rwa [norm_neg])
  rw [norm_neg] at h2
  have e : formV τ - (16 * nome τ + 64 * nome τ ^ 3) =
      ((E2 (halveShift τ) - (1 - 24 * -nome τ - 72 * (-nome τ) ^ 2 - 96 * (-nome τ) ^ 3)) -
        (E2 (halve τ) - (1 - 24 * nome τ - 72 * nome τ ^ 2 - 96 * nome τ ^ 3))) / 3 := by
    rw [formV]; ring
  rw [e, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  exact (norm_sub_le _ _).trans (by linarith)

-- If `r = exp(π i τ)` has absolute value at most `1 / 20`, then `formW` agrees with the terms of
-- order at most three of its expansion in `r` up to `200 |r|⁴`.
lemma norm_formW_sub_le (h : ‖nome τ‖ ≤ 1 / 20) :
    ‖formW τ - (1 - 8 * nome τ + 24 * nome τ ^ 2 - 32 * nome τ ^ 3)‖ ≤ 200 * ‖nome τ‖ ^ 4 := by
  have h1 := norm_E2_sub_one_le (qParam_double τ) (by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (h.trans (by norm_num)) (by norm_num)).trans h)
  have h2 := norm_E2_sub_le (qParam_halveShift τ) (by rwa [norm_neg])
  rw [norm_neg] at h2
  rw [norm_pow] at h1
  have e : formW τ - (1 - 8 * nome τ + 24 * nome τ ^ 2 - 32 * nome τ ^ 3) =
      (4 * (E2 (double τ) - 1) - (E2 (halveShift τ) -
        (1 - 24 * -nome τ - 72 * (-nome τ) ^ 2 - 96 * (-nome τ) ^ 3))) / 3 := by
    rw [formW]; ring
  rw [e, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_ofNat]
  linarith

end

end MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal
