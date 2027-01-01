/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.SchulzBernoulliOptimum.Internal.NormalComparison
import MathlibExt.Probability.Distributions.GaussianTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The error of the normal approximation left of `k / n`

The target `err n k p ≤ cE * (1 - 2 * (p * (1 - p)))` holds for `0 < k < n` and `0 < p ≤ k / n`, and
for `n > 0`, `0 < p < 1` at either endpoint `k = 0` or `k = n`. The central mass is the binomial
mass at `k` for the success probability `k / n`.
-/

open Real Set ProbabilityTheory MeasureTheory
open MathlibExt.InformationTheory renaming bernoulliKL → kl

@[expose] public section

namespace BerryEsseenWanted.SchulzBernoulliOptimum.Internal

/-! ### The error in terms of the mass at `k / n` -/

private lemma target_nonneg (p : ℝ) : 0 ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have := target_ge_half p
  nlinarith [sq_nonneg (2 * p - 1)]

private lemma err_eq_zscore {n k : ℕ} (hn0 : 0 < n) {κ : ℝ} (hκ : κ = (k : ℝ) / n) (p : ℝ) :
    err n k p = √(n * (p * (1 - p))) * (√(2 * π) *
      (1 - binomTail n (k + 1) p - cdf (gaussianReal 0 1) (zscore n κ p))) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hx : ((k : ℝ) - n * p) / √(n * (p * (1 - p))) = zscore n κ p := by
    rw [zscore, hk', ← mul_sub]
  rw [err, hx, Psi]
  ring

/-- For `0 < k < n`, `0 < p ≤ κ = k / n` and `c ≥ 0`, if the lower tail at `κ` is at most
`1/2 + c * bmass n k κ`, then `err n k p ≤ c * √(p * (1 - p) / (κ * (1 - κ)))`. -/
private lemma err_left_le {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ c : ℝ} (hκ : κ = (k : ℝ) / n)
    (hc : 0 ≤ c) (hanchor : 1 - binomTail n (k + 1) κ ≤ 1 / 2 + c * bmass n k κ)
    {p : ℝ} (hp : p ∈ Ioc 0 κ) :
    err n k p ≤ c * √(p * (1 - p) / (κ * (1 - κ))) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (Nat.cast_pos.mpr hk) hn
  have hκ1 : κ < 1 := by rw [hκ, div_lt_one hn]; exact_mod_cast hkn
  have hvκ : 0 < κ * (1 - κ) := mul_pos hκ0 (by linarith)
  have hv : 0 < p * (1 - p) := mul_pos hp.1 (by linarith [hp.2])
  have hσ : 0 < √(n * (p * (1 - p))) := sqrt_pos.mpr (mul_pos hn hv)
  have hσκ : 0 < √(n * (κ * (1 - κ))) := sqrt_pos.mpr (mul_pos hn hvκ)
  have hb := central_mass_le_one hk hkn hκ
  have hb0 := bmass_pos hkn.le ⟨hκ0, hκ1⟩
  have hR : 0 ≤ c * √(p * (1 - p) / (κ * (1 - κ))) := by positivity
  have hx : ((k : ℝ) - n * p) / √(n * (p * (1 - p))) = zscore n κ p := by
    rw [zscore, hk', ← mul_sub]
  have herr : err n k p = √(n * (p * (1 - p))) * (√(2 * π) *
      (1 - binomTail n (k + 1) p - cdf (gaussianReal 0 1) (zscore n κ p))) := by
    rw [err, hx, Psi]
    ring
  -- the scaled central mass bounds the scaled error
  have key : √(n * (p * (1 - p))) * (√(2 * π) * (c * bmass n k κ)) ≤
      c * √(p * (1 - p) / (κ * (1 - κ))) := by
    have e₁ : √(n * (p * (1 - p))) =
        √(p * (1 - p) / (κ * (1 - κ))) * √(n * (κ * (1 - κ))) := by
      rw [← sqrt_mul (by positivity)]
      congr 1
      field_simp
    rw [e₁]
    calc _ = c * √(p * (1 - p) / (κ * (1 - κ))) *
          (√(2 * π) * √(n * (κ * (1 - κ))) * bmass n k κ) := by ring
      _ ≤ c * √(p * (1 - p) / (κ * (1 - κ))) * 1 := mul_le_mul_of_nonneg_left hb hR
      _ = _ := mul_one _
  have hS : 1 - binomTail n (k + 1) p - cdf (gaussianReal 0 1) (zscore n κ p) ≤
      c * bmass n k κ := by
    have hpos : 0 ≤ c * bmass n k κ := mul_nonneg hc hb0.le
    rcases hp.2.eq_or_lt with rfl | hlt
    · have : zscore n p p = 0 := by simp [zscore]
      rw [this, cdf_gaussianReal_zero]
      linarith
    · rcases left_dichotomy hk hkn hκ hb ⟨hp.1, hlt⟩ with h | h
      · exact h.trans hpos
      · linarith
  rw [herr]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS sqrt_two_pi_pos.le)
    hσ.le).trans key

/-- The target holds for `0 < k < n` and `0 < p ≤ k / n ≤ 1/2`. -/
private lemma err_left_of_le_half {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ}
    (hκ : κ = (k : ℝ) / n)
    (h : κ ≤ 1 / 2) {p : ℝ} (hp : p ∈ Ioc 0 κ) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have h₁ := err_left_le hk hkn hκ (c := (2 - κ) / 3) (by linarith)
    (anchor_left hk hkn hκ h) hp
  have hvκ : 0 < κ * (1 - κ) := mul_pos (hp.1.trans_le hp.2) (by linarith)
  have h₂ : √(p * (1 - p) / (κ * (1 - κ))) ≤ 1 := by
    apply Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
    rw [one_pow, div_le_one hvκ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (show 0 ≤ 1 - κ - p by linarith [hp.2])]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (2 - κ) / 3 by linarith)
  linarith [target_ge p, hp.2]

/-- The target holds for `0 < k < n`, `0 < p ≤ k / n` and `1/2 ≤ k / n ≤ 61/100`. -/
private lemma err_left_of_mid {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ} (hκ : κ = (k : ℝ) / n)
    (h : 1 / 2 ≤ κ) (h' : κ ≤ 61 / 100) {p : ℝ} (hp : p ∈ Ioc 0 κ) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have h₁ := err_left_le hk hkn hκ (c := 1 / 2) (by norm_num)
    (by linarith [anchor_right hk hkn hκ h]) hp
  have hvκ : 2379 / 10000 ≤ κ * (1 - κ) := by nlinarith
  have h₂ : √(p * (1 - p) / (κ * (1 - κ))) ≤ 1027 / 1000 := by
    apply Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by linarith)]
    linarith only [sq_nonneg (p - 1 / 2), hvκ]
  linarith only [target_ge_half p, sq_nonneg (2 * p - 1), h₁, h₂]

/-- For `0 < k < n`, `0 < p < κ = k / n` and `p ≤ p₁ ≤ κ`, let `M ≥ 0` bound the product of
`√n * √(2π) / 2` and the unscaled one-sided error at `p₁`. Then `err n k p ≤ M`. -/
private lemma err_left_mono {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ} (hκ : κ = (k : ℝ) / n)
    {p p₁ M : ℝ} (hp : p ∈ Ioo 0 κ) (hpp : p ≤ p₁) (hp₁ : p₁ ≤ κ) (hM : 0 ≤ M)
    (h : √n / 2 * (√(2 * π) *
      (1 - binomTail n (k + 1) p₁ - cdf (gaussianReal 0 1) (zscore n κ p₁))) ≤ M) :
    err n k p ≤ M := by
  have hn0 : 0 < n := by omega
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hσ : √(n * (p * (1 - p))) ≤ √n / 2 := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, sq_sqrt hn.le]
    linarith only [mul_nonneg hn.le (sq_nonneg (p - 1 / 2))]
  rw [err_eq_zscore hn0 hκ]
  set S := 1 - binomTail n (k + 1) p - cdf (gaussianReal 0 1) (zscore n κ p)
  rcases le_or_gt S 0 with hS | hS
  · refine le_trans ?_ hM
    exact mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _)
      (mul_nonpos_of_nonneg_of_nonpos sqrt_two_pi_pos.le hS)
  · refine le_trans ?_ h
    rcases left_dichotomy_aux hk hkn hκ (central_mass_le_one hk hkn hκ) hp hpp hp₁ with h' | h'
    · exact absurd h' (not_le.mpr hS)
    · exact mul_le_mul hσ (mul_le_mul_of_nonneg_left h' sqrt_two_pi_pos.le)
        (mul_nonneg sqrt_two_pi_pos.le hS.le) (by positivity)

/-! ### The entropic bound, for `k / n ≥ 1/2` -/

/-- An upper bound for `Psi b - Psi x` when `x ≥ 0`, `δ ≥ 0` and `x + δ ≤ b`. -/
private lemma Psi_sub_le_sharp {x δ b : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) (hb : x + δ ≤ b) :
    Psi b - Psi x ≤ (b - x) * (exp (-(x ^ 2 / 2)) / (1 + x * δ / 2)) := by
  have hden (y : ℝ) (hy : 0 ≤ y) : 0 < 1 + x * y / 2 := by positivity
  -- up to `x + δ`
  have h₁ : Psi (x + δ) - Psi x ≤ δ * (exp (-(x ^ 2 / 2)) / (1 + x * δ / 2)) := by
    have h := sub_le_sub_of_deriv (f := fun y ↦ Psi (x + y))
      (f' := fun y ↦ exp (-((x + y) ^ 2 / 2)) * 1)
      (g := fun y ↦ y / (1 + x * y / 2) * exp (-(x ^ 2 / 2)))
      (g' := fun y ↦ 1 / (1 + x * y / 2) ^ 2 * exp (-(x ^ 2 / 2))) hδ
      (fun y _ ↦ (hasDerivAt_Psi _).comp y ((hasDerivAt_id y).const_add x))
      (fun y hy ↦ by
        have hd := hden y hy.1
        have i := hasDerivAt_id y
        refine ((i.div
          (((i.const_mul x).div_const 2).const_add 1) hd.ne').mul_const _).congr_deriv ?_
        simp only [id]
        congr 1
        congr 1
        ring)
      (fun y hy ↦ by
        have hy0 := hy.1.le
        rw [mul_one]
        have e₁ : exp (-((x + y) ^ 2 / 2)) = exp (-(x * y + y ^ 2 / 2)) * exp (-(x ^ 2 / 2)) := by
          rw [← exp_add]; congr 1; ring
        rw [e₁]
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        rw [exp_neg, one_div]
        apply inv_anti₀ (pow_pos (hden y hy0) 2)
        have h₂ := Real.quadratic_le_exp_of_nonneg (mul_nonneg hx hy0)
        have h₃ : exp (x * y) ≤ exp (x * y + y ^ 2 / 2) :=
          exp_le_exp.mpr (by linarith only [sq_nonneg y])
        linarith only [mul_nonneg (mul_nonneg hx hx) (mul_nonneg hy0 hy0), h₂, h₃])
    simp only [add_zero, zero_div, zero_mul, sub_zero] at h
    calc _ ≤ _ := h
      _ = _ := by ring
  -- beyond `x + δ`
  have h₂ := Psi_sub_le_mul (add_nonneg hx hδ) hb
  have h₃ : exp (-((x + δ) ^ 2 / 2)) ≤ exp (-(x ^ 2 / 2)) / (1 + x * δ / 2) := by
    rw [le_div_iff₀ (hden δ hδ)]
    have e₁ : exp (-(x ^ 2 / 2)) = exp (-((x + δ) ^ 2 / 2)) * exp (x * δ + δ ^ 2 / 2) := by
      rw [← exp_add]; congr 1; ring
    rw [e₁]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have := Real.add_one_le_exp (x * δ + δ ^ 2 / 2)
    linarith only [mul_nonneg hx hδ, sq_nonneg δ, this]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hb)
  have e : (b - x) * (exp (-(x ^ 2 / 2)) / (1 + x * δ / 2)) =
      δ * (exp (-(x ^ 2 / 2)) / (1 + x * δ / 2)) +
        (b - (x + δ)) * (exp (-(x ^ 2 / 2)) / (1 + x * δ / 2)) := by ring
  rw [e]
  linarith

private lemma sharp_factor {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 5 / 7) :
    21 / 25 + 3 / 2 * ((x ^ 2 + x * δ) / 2) ≤ exp (x ^ 2 / 2) * (1 + x * δ / 2) := by
  have h₁ := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x ^ 2 / 2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1 + x * δ / 2 by positivity)
  refine le_trans ?_ h₂
  -- linear in `δ`
  have p₀ : 0 ≤ 4 / 25 - x ^ 2 / 4 + x ^ 4 / 8 := by linarith only [sq_nonneg (x ^ 2 - 1)]
  have p₁ : 0 ≤ 4 / 25 - x ^ 2 / 4 + x ^ 4 / 8 +
      5 / 7 * (-(x / 4) + x ^ 3 / 4 + x ^ 5 / 16) := by
    have q := sq_nonneg (x - 73 / 100)
    linarith only [mul_nonneg hx q, mul_nonneg (pow_nonneg hx 2) q, mul_nonneg (pow_nonneg hx 3) q,
      p₀, q]
  have e : (1 + x ^ 2 / 2 + (x ^ 2 / 2) ^ 2 / 2) * (1 + x * δ / 2) -
      (21 / 25 + 3 / 2 * ((x ^ 2 + x * δ) / 2)) =
      (1 - 7 / 5 * δ) * (4 / 25 - x ^ 2 / 4 + x ^ 4 / 8) + 7 / 5 * δ *
        (4 / 25 - x ^ 2 / 4 + x ^ 4 / 8 + 5 / 7 * (-(x / 4) + x ^ 3 / 4 + x ^ 5 / 16)) := by ring
  have := add_nonneg (mul_nonneg (show 0 ≤ 1 - 7 / 5 * δ by linarith only [hδ1]) p₀)
    (mul_nonneg (show 0 ≤ 7 / 5 * δ by linarith only [hδ]) p₁)
  linarith only [this]

/-- For `0 < k < n`, `κ = k / n ≥ 1/2` and `(k + 1/2) / n < 1`, the lower tail at `(k + 1/2) / n` is
at most one half. -/
private lemma half_tail_le {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ} (hκ : κ = (k : ℝ) / n)
    (h : 1 / 2 ≤ κ) (h1 : κ + 1 / (2 * n) < 1) :
    1 - binomTail n (k + 1) (κ + 1 / (2 * n)) ≤ 1 / 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2n : 1 / (2 * n : ℝ) * n = 1 / 2 := by field_simp
  have h2n0 : 0 < 1 / (2 * n : ℝ) := by positivity
  have hanch := anchor_right hk hkn hκ h
  have hg := tail_growth_linear hk hkn hκ (z := 1 / (2 * n)) h2n0.le (by linarith) h1
  rw [mul_right_comm, mul_comm (n : ℝ) (1 / (2 * n)), h2n] at hg
  linarith

/-- The entropic error bound for `0 < k < n`, `κ = k / n ≥ 1/2`, `0 < p < κ` and
`n * p * (1 - p) ≥ 1/2`. -/
private lemma err_left_entropic {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ} (hκ : κ = (k : ℝ) / n)
    (h : 1 / 2 ≤ κ) {p : ℝ} (hp : p ∈ Ioo 0 κ) (hσ1 : 1 / 2 ≤ n * (p * (1 - p))) :
    err n k p * (21 / 25 + 3 / 2 * ((n * (κ - p) ^ 2 + (κ - p) / 2) / (2 * (p * (1 - p))))) ≤
      1 / 2 + ((2 * κ - 1 + 1 / n) * (n * (κ - p) ^ 2 + (κ - p) + 1 / (4 * n)) +
        (1 - p) * (κ - p + 1 / (2 * n))) /
          (2 * ((1 - (2 * κ - 1 + 1 / n) ^ 2) / 2 + (κ - p + 1 / (2 * n)))) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hκ1 : κ < 1 := by rw [hκ, div_lt_one hn]; exact_mod_cast hkn
  have hkn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have h2n0 : 0 < 1 / (2 * n : ℝ) := by positivity
  have hq : 0 < 1 - p := by linarith [hp.2]
  have hv : 0 < p * (1 - p) := mul_pos hp.1 hq
  have hnv : 0 < n * (p * (1 - p)) := mul_pos hn hv
  have hσ : 0 < √(n * (p * (1 - p))) := sqrt_pos.mpr hnv
  have hσ2 : √(n * (p * (1 - p))) ^ 2 = n * (p * (1 - p)) := sq_sqrt hnv.le
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = κ + 1 / (2 * n) := ⟨_, rfl⟩
  have hnK : n * K = k + 1 / 2 := by rw [hK, hk']; field_simp
  have hK1 : K < 1 := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hn.le
    linarith
  have hK0 : 0 < K := by linarith
  have hpK : p < K := by linarith [hp.2]
  have hF : 1 - binomTail n (k + 1) K ≤ 1 / 2 := by
    rw [hK]; exact half_tail_le hk hkn hκ h (by rw [← hK]; exact hK1)
  have hNK : ((k : ℝ) + 1) / K * K = k + 1 := by field_simp
  have ht := tail_le_gaussian_left hkn (by linarith) hK1 hNK hnK hF ⟨hp.1, hpK⟩
  have hkl := kl_upper (by linarith : 1 / 2 ≤ K) hK1 hp.1 hpK.le
  -- notation
  set v := p * (1 - p) with hvdef
  set a := κ - p with hadef
  have ha : 0 < a := sub_pos.mpr hp.2
  set u := a + 1 / (2 * n) with hudef
  have hu : 0 < u := by positivity
  have huK : K - p = u := by rw [hK, hudef, hadef]; ring
  have hE : 2 * κ - 1 + 1 / n = 2 * K - 1 := by rw [hK]; field_simp; ring
  rw [hE]
  set E := 2 * K - 1 with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; linarith
  have hB : K * (3 - 2 * K) - p = (1 - E ^ 2) / 2 + u := by rw [← huK, hEdef]; ring
  set B := (1 - E ^ 2) / 2 + u with hBdef
  have hB0 : 0 < B := by rw [← hB]; exact kl_den_pos' hK1 hp.1 hpK.le
  set X := n * a ^ 2 with hXdef
  set D := 1 / 2 + (E * (X + a + 1 / (4 * n)) + (1 - p) * u) / (2 * B) with hDdef
  have hX : 0 ≤ X := by positivity
  have hD2 : 1 / 2 ≤ D := by
    rw [hDdef]
    have : 0 ≤ (E * (X + a + 1 / (4 * n)) + (1 - p) * u) / (2 * B) := by positivity
    linarith only [this]
  -- the entropic abscissa
  set W := √(2 * ((k + 1) / K) * kl K p) with hWdef
  have hWσ : √(n * v) * W ≤ n * a + D := by
    have h₁ : (√(n * v) * W) ^ 2 ≤ (n * a + D) ^ 2 := by
      have hkl0 : 0 ≤ kl K p := (kl_pos_left hK1 hp.1 hpK).le
      rw [mul_pow, hσ2, hWdef, sq_sqrt (by positivity)]
      rw [huK, hB] at hkl
      have h₂ : n * v * (2 * ((k + 1) / K) * kl K p) ≤
          n * v * (2 * ((k + 1) / K) * (K * u ^ 2 / (p * B))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkl (by positivity)) hnv.le
      refine h₂.trans ?_
      have e₁ : n * v * (2 * ((k + 1) / K) * (K * u ^ 2 / (p * B))) =
          (n * u) ^ 2 * ((2 * (k + 1) / n) * (1 - p) / B) := by
        have := hp.1.ne'
        rw [hvdef]
        field_simp
      have e₂ : 2 * ((k : ℝ) + 1) / n * (1 - p) = B + (E * u + (1 - p) / n) := by
        have : (k : ℝ) + 1 = n * K + 1 / 2 := by rw [hnK]; ring
        rw [this, hBdef, hEdef, ← huK]
        field_simp
        ring
      have e₃ : n * a + D = n * u * (1 + (E * u + (1 - p) / n) / (2 * B)) := by
        rw [hDdef, hXdef, hudef]
        field_simp
        ring
      rw [e₁, e₂, e₃, mul_pow (n * u)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have e₄ : (B + (E * u + (1 - p) / n)) / B = 1 + 2 * ((E * u + (1 - p) / n) / (2 * B)) := by
        field_simp
      rw [e₄]
      generalize (E * u + (1 - p) / n) / (2 * B) = r
      have e₅ : (1 + r) ^ 2 = 1 + 2 * r + r ^ 2 := by ring
      rw [e₅]
      linarith only [sq_nonneg r]
    exact abs_le_of_sq_le_sq' h₁ (by positivity) |>.2
  have hx : ((k : ℝ) - n * p) / √(n * v) = n * a / √(n * v) := by rw [hk', hadef]; ring
  have hWb : W ≤ (n * a + D) / √(n * v) := by
    rw [le_div_iff₀ hσ]
    linarith only [hWσ]
  -- the Gaussian window
  have hb : n * a / √(n * v) + 1 / (2 * √(n * v)) ≤ (n * a + D) / √(n * v) := by
    have e : n * a / √(n * v) + 1 / (2 * √(n * v)) = (n * a + 1 / 2) / √(n * v) := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith only [hD2]) hσ.le
  have hx0 : 0 ≤ n * a / √(n * v) := by positivity
  have hδ0 : 0 ≤ 1 / (2 * √(n * v)) := by positivity
  have hδ1 : 1 / (2 * √(n * v)) ≤ 5 / 7 := by
    have h₁ : 7 / 10 ≤ √(n * v) := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hσ1])
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [h₁]
  have h₁ := Psi_sub_le_sharp hx0 hδ0 hb
  have h₂ := sharp_factor hx0 hδ0 hδ1
  have e₁ : ((n * a / √(n * v)) ^ 2 + n * a / √(n * v) * (1 / (2 * √(n * v)))) / 2 =
      (n * a ^ 2 + a / 2) / (2 * v) := by
    have : √(n * v) * √(n * v) = n * v := mul_self_sqrt hnv.le
    rw [div_pow, hσ2, div_mul_div_comm, show √(n * v) * (2 * √(n * v)) = 2 * (n * v) by
      linarith only [hσ2]]
    field_simp
  rw [e₁] at h₂
  have e₂ : (n * a + D) / √(n * v) - n * a / √(n * v) = D / √(n * v) := by ring
  rw [e₂] at h₁
  have h₃ : err n k p ≤ √(n * v) * (Psi ((n * a + D) / √(n * v)) - Psi (n * a / √(n * v))) := by
    rw [err, ← hvdef, hx]
    apply mul_le_mul_of_nonneg_left _ hσ.le
    have h₄ : √(2 * π) * (1 - binomTail n (k + 1) p) ≤ Psi W :=
      mul_le_mul_of_nonneg_left ht sqrt_two_pi_pos.le
    linarith only [Psi_mono hWb, h₄]
  set F := exp ((n * a / √(n * v)) ^ 2 / 2) * (1 + n * a / √(n * v) * (1 / (2 * √(n * v))) / 2)
  have hF0 : 0 < F := by positivity
  have h₅ : √(n * v) * (Psi ((n * a + D) / √(n * v)) - Psi (n * a / √(n * v))) ≤ D / F := by
    refine (mul_le_mul_of_nonneg_left h₁ hσ.le).trans_eq ?_
    rw [exp_neg]
    simp only [F]
    field_simp
  have h₆ := h₃.trans h₅
  rw [le_div_iff₀ hF0] at h₆
  rcases le_total 0 (err n k p) with h₇ | h₇
  · exact (mul_le_mul_of_nonneg_left h₂ h₇).trans h₆
  · refine (mul_nonpos_of_nonpos_of_nonneg h₇ (by positivity)).trans (by linarith only [hD2])

/-! The lemmas `cert_*` establish polynomial nonnegativity under their stated parameter bounds. -/

private lemma cert_entropic_main_1 {e a : ℝ} (h₀ : 0 ≤ 54 / 221 + 300 / 221 * e - 600 / 221 * a)
    (h₁ : 0 ≤ 275 / 221 - 300 / 221 * e - 600 / 221 * a) (h₂ : 0 ≤ -108 / 221 + 1200 / 221 * a) :
    0 ≤ 2 * (((1 - e) / 2) + (e + 2 * a) * (((1 - e) / 2) - a - 1 / 24)) * ((1 - e ^ 2) *
      (1027 / 2000 * (21 / 25) * (1 + e ^ 2) - 1 / 2) + 1027 / 2000 * (3 / 2) * (1 + e ^ 2) * (24 *
      a ^ 2 + a)) - (1 - e ^ 2) * ((e + 2 * a + 1 / 12) * (12 * a ^ 2 + a + 1 / 48) + ((1 -
      e) / 2) * (a + 1 / 24)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 54 / 221 + 300 / 221 * e - 600 / 221 * a := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 275 / 221 - 300 / 221 * e - 600 / 221 * a := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = -108 / 221 + 1200 / 221 * a := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 236716291845739 / 40500000000000000 * x ^ 6 + y *
        (170401945404845039 / 486000000000000000 * x ^ 5 + y *
        (2418945519440667799 / 2025000000000000000 * x ^ 4 + y *
        (29386825630311211 / 27000000000000000 * x ^ 3 + y *
        (16294468737294977 / 40500000000000000 * x ^ 2 + y * (130038104101 / 900000000000 * x + y *
        (22376959297 / 450000000000)))))) + z * (320610257869529 / 6750000000000000 * x ^ 5 + y *
        (814135149740211947 / 324000000000000000 * x ^ 4 + y *
        (51041714693584774267 / 8100000000000000000 * x ^ 3 + y *
        (11253117499902429 / 2000000000000000 * x ^ 2 + y *
        (117152008807453727 / 40500000000000000 * x + y * (1413062114339 / 1800000000000))))) + z *
        (2229918599237483 / 16200000000000000 * x ^ 4 + y *
        (13462118127325324849 / 1944000000000000000 * x ^ 3 + y *
        (110918159998368349919 / 8100000000000000000 * x ^ 2 + y *
        (381860758931187511 / 36000000000000000 * x + y *
        (561195819104904977 / 162000000000000000)))) + z * (2657272984797281 / 16200000000000000 *
        x ^ 3 + y * (36311320976103547391 / 3888000000000000000 * x ^ 2 + y *
        (453403247365038169267 / 32400000000000000000 * x + y *
        (1401515382860258161 / 216000000000000000))) + z * (199887442389979 / 2880000000000000 *
        x ^ 2 + y * (1383199676471060789 / 216000000000000000 * x + y *
        (179866610300430579049 / 32400000000000000000)) + z *
        (3775895448256963 / 162000000000000000 * x + y *
        (1442910454006958753 / 777600000000000000) + z *
        (4738068921205819 / 216000000000000000)))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_entropic_main_2 {e a : ℝ} (h₀ : 0 ≤ 600 / 221 * e)
    (h₁ : 0 ≤ 275 / 221 - 300 / 221 * e - 600 / 221 * a)
    (h₂ : 0 ≤ -54 / 221 - 300 / 221 * e + 600 / 221 * a) :
    0 ≤ 2 * (((1 - e) / 2) + (e + 2 * a) * (((1 - e) / 2) - a - 1 / 24)) * ((1 - e ^ 2) *
      (1027 / 2000 * (21 / 25) * (1 + e ^ 2) - 1 / 2) + 1027 / 2000 * (3 / 2) * (1 + e ^ 2) * (24 *
      a ^ 2 + a)) - (1 - e ^ 2) * ((e + 2 * a + 1 / 12) * (12 * a ^ 2 + a + 1 / 48) + ((1 -
      e) / 2) * (a + 1 / 24)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 600 / 221 * e := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 275 / 221 - 300 / 221 * e - 600 / 221 * a := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = -54 / 221 - 300 / 221 * e + 600 / 221 * a := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 4738068921205819 / 216000000000000000 * x ^ 6 + y *
        (1442910454006958753 / 777600000000000000 * x ^ 5 + y *
        (179866610300430579049 / 32400000000000000000 * x ^ 4 + y *
        (1401515382860258161 / 216000000000000000 * x ^ 3 + y *
        (561195819104904977 / 162000000000000000 * x ^ 2 + y * (1413062114339 / 1800000000000 * x +
        y * (22376959297 / 450000000000)))))) + z * (2429170302662213 / 10125000000000000 * x ^ 5 +
        y * (5905991065483605431 / 486000000000000000 * x ^ 4 + y *
        (1576847416061450341 / 51840000000000000 * x ^ 3 + y * (6797697492860471 / 240000000000000 *
        x ^ 2 + y * (4385617879481 / 400000000000 * x + y * (641512005119 / 450000000000))))) + z *
        (29871650496980567 / 25920000000000000 * x ^ 4 + y * (67046751128353357 / 2073600000000000 *
        x ^ 3 + y * (13056331539286901 / 207360000000000 * x ^ 2 + y *
        (147814384499401 / 3600000000000 * x + y * (15252723121213 / 1800000000000)))) + z *
        (2564848383157 / 864000000000 * x ^ 3 + y * (454841629251349 / 10368000000000 * x ^ 2 + y *
        (1675925566607 / 28800000000 * x + y * (141434787449 / 7200000000))) + z *
        (6075481103 / 1440000000 * x ^ 2 + y * (175184735477 / 5760000000 * x + y *
        (1457110570273 / 72000000000)) + z * (186161861 / 60000000 * x + y *
        (6198854933 / 720000000) + z * (183543 / 200000)))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_entropic_main {e a : ℝ} (h₀ : 0 ≤ 300 / 221 * e)
    (h₁ : 0 ≤ 275 / 221 - 300 / 221 * e - 600 / 221 * a) (h₂ : 0 ≤ -54 / 221 + 600 / 221 * a) :
    0 ≤ 2 * (((1 - e) / 2) + (e + 2 * a) * (((1 - e) / 2) - a - 1 / 24)) * ((1 - e ^ 2) *
      (1027 / 2000 * (21 / 25) * (1 + e ^ 2) - 1 / 2) + 1027 / 2000 * (3 / 2) * (1 + e ^ 2) * (24 *
      a ^ 2 + a)) - (1 - e ^ 2) * ((e + 2 * a + 1 / 12) * (12 * a ^ 2 + a + 1 / 48) + ((1 -
      e) / 2) * (a + 1 / 24)) := by
  rcases le_total (-54 / 221 + 600 / 221 * a) (300 / 221 * e) with h | h
  · exact cert_entropic_main_1 (by linarith) (by linarith) (by linarith)
  · exact cert_entropic_main_2 (by linarith) (by linarith) (by linarith)

private lemma cert_entropic_right {e a : ℝ} (h₀ : 0 ≤ 55 / 13 - 60 / 13 * e - 120 / 13 * a)
    (h₁ : 0 ≤ 120 / 13 * a) (h₂ : 0 ≤ -42 / 13 + 60 / 13 * e) :
    0 ≤ 2 * (((1 - e) / 2) + (e + 2 * a) * (((1 - e) / 2) - a - 1 / 24)) * ((1 - e ^ 2) *
      (1027 / 2000 * (21 / 25) * (1 + e ^ 2) - 1 / 2) + 1027 / 2000 * (3 / 2) * (1 + e ^ 2) * (24 *
      a ^ 2 + a)) - (1 - e ^ 2) * ((e + 2 * a + 1 / 12) * (12 * a ^ 2 + a + 1 / 48) + ((1 -
      e) / 2) * (a + 1 / 24)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 55 / 13 - 60 / 13 * e - 120 / 13 * a := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 120 / 13 * a := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = -42 / 13 + 60 / 13 * e := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 6407923543 / 300000000000 * x ^ 6 + y * (49129914521 / 400000000000 * x ^ 5 + y *
        (2556458132677 / 7200000000000 * x ^ 4 + y * (2030220708109 / 3600000000000 * x ^ 3 + y *
        (3269845343317 / 7200000000000 * x ^ 2 + y * (36174921733 / 240000000000 * x + y *
        (69352623 / 10000000000)))))) + z * (131980422349 / 1080000000000 * x ^ 5 + y *
        (2473597230583 / 4320000000000 * x ^ 4 + y * (2698052924227 / 2160000000000 * x ^ 3 + y *
        (2891929430687 / 2160000000000 * x ^ 2 + y * (2489719828763 / 4320000000000 * x + y *
        (180892679 / 5000000000))))) + z * (171360898313 / 648000000000 * x ^ 4 + y *
        (61139044487 / 64000000000 * x ^ 3 + y * (14890883011117 / 10368000000000 * x ^ 2 + y *
        (4324804602017 / 5184000000000 * x + y * (2524831781 / 36000000000)))) + z *
        (23144617709 / 86400000000 * x ^ 3 + y * (155793123643 / 230400000000 * x ^ 2 + y *
        (1163454705487 / 2073600000000 * x + y * (221013641 / 3600000000))) + z *
        (5134809349 / 41472000000 * x ^ 2 + y * (54187562339 / 311040000000 * x + y *
        (2563672343 / 103680000000)) + z * (4926554161 / 248832000000 * x + y *
        (579909 / 128000000) + z * (253391 / 829440000)))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_entropic_edge_a {e a : ℝ} (h₀ : 0 ≤ 12 - 12 * e - 24 * a)
    (h₁ : 0 ≤ -11 + 442 / 41 * e + 24 * a) (h₂ : 0 ≤ 50 / 41 * e) :
    0 ≤ ((1 - e ^ 2) * (1027 / 2000 * (21 / 25) * (1 + e ^ 2) - 1 / 2) + 1027 / 2000 * (3 / 2) *
      (1 + e ^ 2) * (24 * a ^ 2 + a)) - (1 + e) * (12 * a ^ 2 + a + (((1 - e) / 2) - a) / 4 + ((1 -
      e) / 2) * (a + (((1 - e) / 2) - a) / 2)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 12 - 12 * e - 24 * a := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = -11 + 442 / 41 * e + 24 * a := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 50 / 41 * e := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 563129 / 600000 * x ^ 6 + y * (4695557 / 800000 * x ^ 5 + y * (57301 / 3750 * x ^ 4 + y *
        (5087417 / 240000 * x ^ 3 + y * (330547 / 20000 * x ^ 2 + y * (16481071 / 2400000 * x + y *
        (237593 / 200000)))))) + z * (3070873 / 2400000 * x ^ 5 + y * (8385469 / 1200000 * x ^ 4 +
        y * (6073687 / 400000 * x ^ 3 + y * (9852367 / 600000 * x ^ 2 + y * (21221957 / 2400000 *
        x + y * (759091 / 400000))))) + z * (3563103 / 20000000 * x ^ 4 + y *
        (119790949 / 80000000 * x ^ 3 + y * (138444881 / 40000000 * x ^ 2 + y *
        (10056653 / 3200000 * x + y * (800651 / 800000)))) + z * (5009072237 / 6000000000 * x ^ 3 +
        y * (3317433379 / 1000000000 * x ^ 2 + y * (25003691887 / 6000000000 * x + y *
        (67387759 / 40000000))) + z * (1541283313639 / 937500000000 * x ^ 2 + y *
        (13986527072237 / 3750000000000 * x + y * (1313413711801 / 625000000000)) + z *
        (912241834079 / 1250000000000 * x + y * (494530907977 / 625000000000) + z *
        (52143899301 / 625000000000)))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_entropic_edge_b {e a : ℝ} (h₀ : 0 ≤ -54 / 221 + 600 / 221 * a)
    (h₁ : 0 ≤ -11 + 12 * e + 24 * a) (h₂ : 0 ≤ 2706 / 221 - 12 * e - 5904 / 221 * a) :
    0 ≤ ((1 - e ^ 2) * (1027 / 2000 * (21 / 25) * (1 + e ^ 2) - 1 / 2) + 1027 / 2000 * (3 / 2) *
      (1 + e ^ 2) * (24 * a ^ 2 + a)) - (1 + e) * (12 * a ^ 2 + a + (((1 - e) / 2) - a) / 4 + ((1 -
      e) / 2) * (a + (((1 - e) / 2) - a) / 2)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = -54 / 221 + 600 / 221 * a := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = -11 + 12 * e + 24 * a := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 2706 / 221 - 12 * e - 5904 / 221 * a := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 563129 / 600000 * x ^ 6 + y * (3070873 / 2400000 * x ^ 5 + y * (3563103 / 20000000 *
        x ^ 4 + y * (5009072237 / 6000000000 * x ^ 3 + y * (1541283313639 / 937500000000 * x ^ 2 +
        y * (912241834079 / 1250000000000 * x + y * (52143899301 / 625000000000)))))) + z *
        (10856369 / 7200000 * x ^ 5 + y * (79202279 / 180000000 * x ^ 4 + y *
        (1213062967 / 750000000 * x ^ 3 + y * (3819427937117 / 703125000000 * x ^ 2 + y *
        (3617444827133 / 1125000000000 * x + y * (878746651243 / 1875000000000))))) + z *
        (642126599 / 2160000000 * x ^ 4 + y * (59320963507 / 72000000000 * x ^ 3 + y *
        (4066010009631 / 625000000000 * x ^ 2 + y * (150448858635829 / 27000000000000 * x + y *
        (1626804782261 / 1500000000000)))) + z * (8942981557 / 216000000000 * x ^ 3 + y *
        (2314816920767 / 703125000000 * x ^ 2 + y * (42509609562133 / 9000000000000 * x + y *
        (4458351854983 / 3375000000000))) + z * (77569245266291 / 135000000000000 * x ^ 2 + y *
        (52462543508297 / 27000000000000 * x + y * (24055237426723 / 27000000000000)) + z *
        (13780535371069 / 45000000000000 * x + y * (21214786164923 / 67500000000000) + z *
        (2027235210847 / 45000000000000)))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_entropic_edge_c {e a : ℝ} (h₀ : 0 ≤ -26 / 3 + 26 / 3 * e + 24 * a)
    (h₁ : 0 ≤ 12 - 12 * e - 24 * a) (h₂ : 0 ≤ -7 / 3 + 10 / 3 * e) :
    0 ≤ ((1 - e ^ 2) * (1027 / 2000 * (21 / 25) * (1 + e ^ 2) - 1 / 2) + 1027 / 2000 * (3 / 2) *
      (1 + e ^ 2) * (24 * a ^ 2 + a)) - (1 + e) * (12 * a ^ 2 + a + (((1 - e) / 2) - a) / 4 + ((1 -
      e) / 2) * (a + (((1 - e) / 2) - a) / 2)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = -26 / 3 + 26 / 3 * e + 24 * a := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 12 - 12 * e - 24 * a := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = -7 / 3 + 10 / 3 * e := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 112419291 / 1000000000 * x ^ 4 + y * (741986453 / 2000000000 * x ^ 3 + y *
        (1352600863 / 3000000000 * x ^ 2 + y * (1430588359 / 6000000000 * x + y *
        (138415123 / 3000000000)))) + z * (82093779 / 200000000 * x ^ 3 + y *
        (409650299 / 400000000 * x ^ 2 + y * (63666017 / 75000000 * x + y *
        (282268049 / 1200000000))) + z * (4806729 / 10000000 * x ^ 2 + y * (16205291 / 20000000 *
        x + y * (21126749 / 60000000)) + z * (148683 / 1000000 * x + y * (293991 / 2000000) + z *
        (0)))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_entropic_edge_d {e a : ℝ} (h₀ : 0 ≤ 120 / 13 * a)
    (h₁ : 0 ≤ -11 + 12 * e + 24 * a) (h₂ : 0 ≤ 12 - 12 * e - 432 / 13 * a) :
    0 ≤ ((1 - e ^ 2) * (1027 / 2000 * (21 / 25) * (1 + e ^ 2) - 1 / 2) + 1027 / 2000 * (3 / 2) *
      (1 + e ^ 2) * (24 * a ^ 2 + a)) - (1 + e) * (12 * a ^ 2 + a + (((1 - e) / 2) - a) / 4 + ((1 -
      e) / 2) * (a + (((1 - e) / 2) - a) / 2)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 120 / 13 * a := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = -11 + 12 * e + 24 * a := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 12 - 12 * e - 432 / 13 * a := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 138415123 / 3000000000 * x ^ 4 + y * (282268049 / 1200000000 * x ^ 3 + y *
        (21126749 / 60000000 * x ^ 2 + y * (293991 / 2000000 * x + y * (0)))) + z *
        (656051741 / 3600000000 * x ^ 3 + y * (144287251 / 240000000 * x ^ 2 + y *
        (31501739 / 72000000 * x + y * (2971 / 75000))) + z * (1062449827 / 4320000000 * x ^ 2 + y *
        (718256053 / 1728000000 * x + y * (62083 / 600000)) + z * (72518431 / 576000000 * x + y *
        (3852323 / 43200000) + z * (582797 / 23040000)))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_variance_ratio_1 {e : ℝ} (h₀ : 0 ≤ e) (h₁ : e ≤ 7 / 80) :
    0 ≤ (1027 / 1000) ^ 2 * (1 + e ^ 2) ^ 2 * (1 - (e + 9 / 50) ^ 2) - (1 - e ^ 2) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 7 / 80 - e := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = e := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  calc 0 ≤ 3367859060736 / 73530625 * x ^ 6 + y * (14763740184576 / 73530625 * x ^ 5 + y *
        (644813332402688 / 1838265625 * x ^ 4 + y * (570164006844032 / 1838265625 * x ^ 3 + y *
        (6733461976526051 / 45956640625 * x ^ 2 + y * (6714162616550373 / 183826562500 * x + y *
        (12878257231586079 / 2941225000000)))))) := by positivity
    _ = _ := by rw [hx, hy]; ring

private lemma cert_variance_ratio_2 {e : ℝ} (h₀ : 7 / 80 ≤ e) (h₁ : e ≤ 7 / 40) :
    0 ≤ (1027 / 1000) ^ 2 * (1 + e ^ 2) ^ 2 * (1 - (e + 9 / 50) ^ 2) - (1 - e ^ 2) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 7 / 40 - e := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = e - 7 / 80 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  calc 0 ≤ 12878257231586079 / 2941225000000 * x ^ 6 + y * (2355624245711349 / 147061250000 *
        x ^ 5 + y * (32342745436193081 / 735306250000 * x ^ 4 + y *
        (9335225109138151 / 91913281250 * x ^ 3 + y * (24836128030111841 / 183826562500 * x ^ 2 +
        y * (4027096184283609 / 45956640625 * x + y *
        (999116477302311 / 45956640625)))))) := by positivity
    _ = _ := by rw [hx, hy]; ring

private lemma cert_variance_ratio_3 {e : ℝ} (h₀ : 7 / 40 ≤ e) (h₁ : e ≤ 7 / 20) :
    0 ≤ (1027 / 1000) ^ 2 * (1 + e ^ 2) ^ 2 * (1 - (e + 9 / 50) ^ 2) - (1 - e ^ 2) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 7 / 20 - e := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = e - 7 / 40 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  calc 0 ≤ 999116477302311 / 2941225000000 * x ^ 6 + y * (496495211143719 / 147061250000 * x ^ 5 +
        y * (9725991734353889 / 735306250000 * x ^ 4 + y * (2354319390530869 / 91913281250 * x ^ 3 +
        y * (4795008471401129 / 183826562500 * x ^ 2 + y * (615025941597651 / 45956640625 * x + y *
        (125054122338639 / 45956640625)))))) := by positivity
    _ = _ := by rw [hx, hy]; ring

private lemma cert_variance_ratio_4 {e : ℝ} (h₀ : 7 / 20 ≤ e) (h₁ : e ≤ 7 / 10) :
    0 ≤ (1027 / 1000) ^ 2 * (1 + e ^ 2) ^ 2 * (1 - (e + 9 / 50) ^ 2) - (1 - e ^ 2) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 7 / 10 - e := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = e - 7 / 20 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  calc 0 ≤ 125054122338639 / 2941225000000 * x ^ 6 + y * (5104611594501 / 14706125000 * x ^ 5 + y *
        (403317092398483 / 367653125000 * x ^ 4 + y * (154605645936811 / 91913281250 * x ^ 3 + y *
        (232981331851151 / 183826562500 * x ^ 2 + y * (17864323504884 / 45956640625 * x + y *
        (456645730356 / 45956640625)))))) := by positivity
    _ = _ := by rw [hx, hy]; ring

private lemma cert_variance_ratio {e : ℝ} (h₀ : 0 ≤ e) (h₁ : e ≤ 7 / 10) :
    0 ≤ (1027 / 1000) ^ 2 * (1 + e ^ 2) ^ 2 * (1 - (e + 9 / 50) ^ 2) - (1 - e ^ 2) := by
  rcases le_total e (7 / 80) with h | h
  · exact cert_variance_ratio_1 (by linarith) h
  rcases le_total e (7 / 40) with h | h
  · exact cert_variance_ratio_2 (by linarith) h
  rcases le_total e (7 / 20) with h | h
  · exact cert_variance_ratio_3 (by linarith) h
  exact cert_variance_ratio_4 h h₁

/-- The polynomial inequality for the entropic bound when `0 < h ≤ 1/12`, `a ≥ 0`, `e ≥ 0`,
`a + h ≤ (1 - e)/2`, `12 * a² ≤ X` and either `a ≥ 9/100` or `e ≥ 7/10`. -/
private lemma entropic_ineq {e a h X : ℝ} (hh0 : 0 < h) (hh : h ≤ 1 / 12) (ha : 0 ≤ a)
    (hah : a + h ≤ (1 - e) / 2) (he0 : 0 ≤ e) (hcase : 9 / 100 ≤ a ∨ 7 / 10 ≤ e)
    (hX : 12 * a ^ 2 ≤ X) :
    (1 - e ^ 2) * ((e + 2 * a + h) * (X + a + h / 4) + (1 - e) / 2 * (a + h / 2)) ≤
      2 * ((1 - (e + 2 * a + h) ^ 2) / 2 + (a + h / 2)) *
        ((1 - e ^ 2) * (1027 / 2000 * (21 / 25) * (1 + e ^ 2) - 1 / 2) +
          1027 / 2000 * (3 / 2) * (1 + e ^ 2) * (2 * X + a)) := by
  have he1 : 0 < 1 - e := by linarith only [hah, ha, hh0]
  have hw : 0 < 1 - e ^ 2 := by
    have := mul_pos he1 (show 0 < 1 + e by linarith only [he0])
    linarith only [this]
  -- the denominator
  have hB : (1 - (e + 2 * a + h) ^ 2) / 2 + (a + h / 2) =
      (1 - e) / 2 + (e + 2 * a + h) * ((1 - e) / 2 - a - h / 2) := by ring
  rw [hB]
  obtain ⟨E, hE⟩ : ∃ E, E = e + 2 * a + h := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = (1 - e) / 2 + E * ((1 - e) / 2 - a - h / 2) := ⟨_, rfl⟩
  rw [← hE, ← hBdef]
  have hE0 : 0 < E := by linarith only [hE, he0, ha, hh0]
  have hE1 : E ≤ 1 := by linarith only [hE, hah, hh0]
  have hBq : 1 - e ≤ 2 * B := by
    have := mul_nonneg hE0.le (show 0 ≤ (1 - e) / 2 - a - h / 2 by linarith only [hah, hh0])
    linarith only [this, hBdef]
  -- reduction to the least value of `X`
  obtain ⟨L, hL⟩ : ∃ L, L = (1 - e ^ 2) * (1027 / 2000 * (21 / 25) * (1 + e ^ 2) - 1 / 2) +
      1027 / 2000 * (3 / 2) * (1 + e ^ 2) * (24 * a ^ 2 + a) := ⟨_, rfl⟩
  have hslope : (1 - e ^ 2) * E ≤ 2 * B * (1027 / 2000 * 3 * (1 + e ^ 2)) := by
    have h₁ := mul_le_mul_of_nonneg_left hE1 hw.le
    have h₂ : (1 - e) * (1027 / 2000 * 3 * (1 + e ^ 2)) ≤
        2 * B * (1027 / 2000 * 3 * (1 + e ^ 2)) := mul_le_mul_of_nonneg_right hBq (by positivity)
    have h₃ : 0 ≤ (1 - e) * (1027 / 2000 * 3 * (1 + e ^ 2) - (1 + e)) :=
      mul_nonneg he1.le (by linarith only [sq_nonneg (e - 1 / 3), sq_nonneg e])
    linarith only [h₁, h₂, h₃]
  suffices hmain : (1 - e ^ 2) * (E * (12 * a ^ 2 + a + h / 4) + (1 - e) / 2 * (a + h / 2)) ≤
      2 * B * L by
    have h₁ := mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hX)
    rw [hL] at hmain
    linarith only [h₁, hmain]
  have hL0 : 0 ≤ L := by
    rw [hL]
    rcases hcase with h' | h'
    · have h₁ : 9 / 50 ≤ 24 * a ^ 2 + a := by
        linarith only [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h'), h']
      have h₂ := mul_le_mul_of_nonneg_left h₁
        (show 0 ≤ 1027 / 2000 * (3 / 2) * (1 + e ^ 2) by positivity)
      have h₃ := mul_nonneg hw.le (sq_nonneg e)
      linarith only [h₂, h₃, sq_nonneg e]
    · have h₁ : 0 ≤ 1027 / 2000 * (21 / 25) * (1 + e ^ 2) - 1 / 2 := by
        linarith only [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h'), h']
      positivity
  have hea : e + 2 * a ≤ E := by linarith only [hE, hh0]
  rcases le_total (a + 1 / 24) ((1 - e) / 2) with hI | hI
  · -- away from the boundary
    have hB1 : (1 - e) / 2 + (e + 2 * a) * ((1 - e) / 2 - a - 1 / 24) ≤ B := by
      have h₁ := mul_le_mul_of_nonneg_right hea (sub_nonneg.mpr hI)
      have h₂ : E * ((1 - e) / 2 - (a + 1 / 24)) ≤ E * ((1 - e) / 2 - a - h / 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hh]) hE0.le
      linarith only [h₁, h₂, hBdef]
    have h₁ : (1 - e ^ 2) * (E * (12 * a ^ 2 + a + h / 4) + (1 - e) / 2 * (a + h / 2)) ≤
        (1 - e ^ 2) * ((e + 2 * a + 1 / 12) * (12 * a ^ 2 + a + 1 / 48) +
          (1 - e) / 2 * (a + 1 / 24)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul (by linarith only [hE, hh]) (by linarith only [hh]) (by positivity)
          (by positivity))
        (mul_le_mul_of_nonneg_left (by linarith only [hh]) (by linarith only [he1]))) hw.le
    have h₂ : 0 ≤ 2 * ((1 - e) / 2 + (e + 2 * a) * ((1 - e) / 2 - a - 1 / 24)) *
        ((1 - e ^ 2) * (1027 / 2000 * (21 / 25) * (1 + e ^ 2) - 1 / 2) +
          1027 / 2000 * (3 / 2) * (1 + e ^ 2) * (24 * a ^ 2 + a)) -
        (1 - e ^ 2) * ((e + 2 * a + 1 / 12) * (12 * a ^ 2 + a + 1 / 48) +
          (1 - e) / 2 * (a + 1 / 24)) := by
      rcases hcase with h' | h'
      · exact cert_entropic_main (by linarith only [he0]) (by linarith only [hI])
          (by linarith only [h'])
      · exact cert_entropic_right (by linarith only [hI]) (by linarith only [ha])
          (by linarith only [h'])
    rw [← hL] at h₂
    have h₃ := mul_le_mul_of_nonneg_right hB1 hL0
    linarith only [h₁, h₂, h₃]
  · -- near the boundary
    have h₁ : (1 - e ^ 2) * (E * (12 * a ^ 2 + a + h / 4) + (1 - e) / 2 * (a + h / 2)) ≤
        (1 - e ^ 2) * (12 * a ^ 2 + a + ((1 - e) / 2 - a) / 4 +
          (1 - e) / 2 * (a + ((1 - e) / 2 - a) / 2)) := by
      apply mul_le_mul_of_nonneg_left (add_le_add _ (mul_le_mul_of_nonneg_left
        (by linarith only [hah]) (by linarith only [he1]))) hw.le
      have h₂ : E * (12 * a ^ 2 + a + h / 4) ≤ 1 * (12 * a ^ 2 + a + h / 4) :=
        mul_le_mul_of_nonneg_right hE1 (by positivity)
      linarith only [h₂, hah]
    have h₂ : 0 ≤ (1 - e ^ 2) * (1027 / 2000 * (21 / 25) * (1 + e ^ 2) - 1 / 2) +
          1027 / 2000 * (3 / 2) * (1 + e ^ 2) * (24 * a ^ 2 + a) -
        (1 + e) * (12 * a ^ 2 + a + ((1 - e) / 2 - a) / 4 +
          (1 - e) / 2 * (a + ((1 - e) / 2 - a) / 2)) := by
      have hae : e + 2 * a ≤ 1 := by linarith only [hah, hh0]
      rcases hcase with h' | h'
      · rcases le_total (a - 9 / 100)
          ((1 - 9 / 50 - e) * ((1 / 2 - 1 / 24 - 9 / 100) / (1 - 9 / 50)))
          with h'' | h''
        · exact cert_entropic_edge_b (by linarith only [h']) (by linarith only [hI])
            (by linarith only [h''])
        · exact cert_entropic_edge_a (by linarith only [hae]) (by linarith only [h''])
            (by linarith only [he0])
      · rcases le_total a ((1 - e) * ((3 / 20 - 1 / 24) / (3 / 10))) with h'' | h''
        · exact cert_entropic_edge_d (by linarith only [ha]) (by linarith only [hI])
            (by linarith only [h''])
        · exact cert_entropic_edge_c (by linarith only [h'']) (by linarith only [hae])
            (by linarith only [h'])
    rw [← hL] at h₂
    have h₃ : (1 - e) * L ≤ 2 * B * L := mul_le_mul_of_nonneg_right hBq hL0
    have h₄ := mul_nonneg he1.le h₂
    have e₁ : (1 - e) * (L - (1 + e) * (12 * a ^ 2 + a + ((1 - e) / 2 - a) / 4 +
          (1 - e) / 2 * (a + ((1 - e) / 2 - a) / 2))) = (1 - e) * L -
        (1 - e ^ 2) * (12 * a ^ 2 + a + ((1 - e) / 2 - a) / 4 +
          (1 - e) / 2 * (a + ((1 - e) / 2 - a) / 2)) := by ring
    rw [e₁] at h₄
    linarith only [h₁, h₃, h₄]

/-- The target holds for `0 < k < n`, `0 < p ≤ k / n`, `k / n ≥ 1/2` and `n ≥ 12`. -/
private lemma err_left_high {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ} (hκ : κ = (k : ℝ) / n)
    (h : 1 / 2 ≤ κ) (hn12 : 12 ≤ n) {p : ℝ} (hp : p ∈ Ioc 0 κ) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn0 : 0 < n := by omega
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hn12' : (12 : ℝ) ≤ n := by exact_mod_cast hn12
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hkn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hκn : κ + 1 / n ≤ 1 := by
    have : (κ + 1 / n) * n = k + 1 := by rw [hk']; field_simp
    by_contra hcon
    have := mul_lt_mul_of_pos_right (not_le.mp hcon) hn
    linarith
  have hh0 : 0 < 1 / (n : ℝ) := by positivity
  have hκ1 : κ < 1 := by linarith
  have hvκ : 0 < κ * (1 - κ) := mul_pos (by linarith) (by linarith)
  -- the case `1/2 ≤ p`
  have main (p : ℝ) (hp : p ∈ Icc (1 / 2) κ) : err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
    have hp0 : 0 < p := by linarith [hp.1]
    have hq : 0 < 1 - p := by linarith [hp.2]
    refine le_trans ?_ (target_ge_half p)
    obtain ⟨e, he⟩ : ∃ e, e = 2 * p - 1 := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, a = κ - p := ⟨_, rfl⟩
    have he0 : 0 ≤ e := by linarith [hp.1]
    have ha0 : 0 ≤ a := by linarith [hp.2]
    rw [← he]
    by_cases hc : (a ≤ 9 / 100 ∧ e ≤ 7 / 10) ∨ a = 0
    · -- close to `κ`
      have h₁ := err_left_le hk hkn hκ (c := 1 / 2) (by norm_num)
        (by linarith [anchor_right hk hkn hκ h]) ⟨hp0, hp.2⟩
      have h₂ : √(p * (1 - p) / (κ * (1 - κ))) ≤ 1027 / 1000 * (1 + e ^ 2) := by
        apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [div_le_iff₀ hvκ]
        have e₁ : p * (1 - p) = (1 - e ^ 2) / 4 := by rw [he]; ring
        have e₂ : κ * (1 - κ) = (1 - (e + 2 * a) ^ 2) / 4 := by rw [he, ha]; ring
        have h1027 : (1 : ℝ) ≤ (1027 / 1000 * (1 + e ^ 2)) ^ 2 := by
          have : (1 : ℝ) ≤ 1027 / 1000 * (1 + e ^ 2) := by linarith only [sq_nonneg e]
          nlinarith
        rcases hc with ⟨h₃, h₄⟩ | h₃
        · have h₅ := cert_variance_ratio he0 h₄
          rw [e₁, e₂]
          have h₆ : (e + 2 * a) ^ 2 ≤ (e + 9 / 50) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by linarith only [h₃]) 2
          have h₇ := mul_le_mul_of_nonneg_left h₆ (sq_nonneg (1027 / 1000 * (1 + e ^ 2)))
          have e₃ : (1027 / 1000 * (1 + e ^ 2)) ^ 2 = (1027 / 1000) ^ 2 * (1 + e ^ 2) ^ 2 := by ring
          rw [e₃] at h₇ ⊢
          linarith only [h₅, h₇]
        · have : κ = p := by linarith only [ha, h₃]
          rw [this]
          have hv : 0 < p * (1 - p) := mul_pos hp0 hq
          nlinarith only [h1027, hv]
      linarith only [h₁, h₂]
    · -- away from `κ`
      push Not at hc
      obtain ⟨hc₁, hc₂⟩ := hc
      have ha1 : 0 < a := lt_of_le_of_ne ha0 (Ne.symm hc₂)
      have hpκ : p < κ := by linarith
      have hσ1 : 1 / 2 ≤ n * (p * (1 - p)) := by
        have h₁ : 1 ≤ n * (1 - p) := by
          have : n * (1 / n) ≤ n * (1 - p) := mul_le_mul_of_nonneg_left (by linarith) hn.le
          rwa [mul_one_div_cancel hn.ne'] at this
        have h₂ := mul_le_mul hp.1 h₁ zero_le_one hp0.le
        calc (1 / 2 : ℝ) = 1 / 2 * 1 := (mul_one _).symm
          _ ≤ p * (n * (1 - p)) := h₂
          _ = _ := by ring
      have h₁ := err_left_entropic hk hkn hκ h ⟨hp0, hpκ⟩ hσ1
      have hcase : 9 / 100 ≤ a ∨ 7 / 10 ≤ e := by
        rcases le_total a (9 / 100) with h₂ | h₂
        · exact Or.inr (hc₁ h₂).le
        · exact Or.inl h₂
      have h₂ := entropic_ineq (e := e) (a := a) (h := 1 / n) (X := n * a ^ 2) hh0
        (by rw [div_le_div_iff₀ hn (by norm_num)]; linarith) ha0 (by rw [he, ha]; linarith) he0
        hcase (by nlinarith only [hn12'])
      have hw : 0 < 1 - e ^ 2 := by
        have : 1 - e ^ 2 = 4 * (p * (1 - p)) := by rw [he]; ring
        rw [this]; positivity
      rw [← ha] at h₁
      have e₁ : 2 * κ - 1 + 1 / n = e + 2 * a + 1 / n := by rw [he, ha]; ring
      have e₂ : 1 - p = (1 - e) / 2 := by rw [he]; ring
      have e₃ : (n * a ^ 2 + a / 2) / (2 * (p * (1 - p))) =
          (2 * (n * a ^ 2) + a) / (1 - e ^ 2) := by
        have : 2 * (p * (1 - p)) = (1 - e ^ 2) / 2 := by rw [he]; ring
        rw [this]
        field_simp
      have e₄ : 1 / (4 * n : ℝ) = 1 / n / 4 := by field_simp
      have e₅ : 1 / (2 * n : ℝ) = 1 / n / 2 := by field_simp
      rw [e₁, e₃, e₂, e₄, e₅] at h₁
      set X := n * a ^ 2
      set B := (1 - (e + 2 * a + 1 / n) ^ 2) / 2 + (a + 1 / n / 2) with hBdef
      set Num := (e + 2 * a + 1 / n) * (X + a + 1 / n / 4) + (1 - e) / 2 * (a + 1 / n / 2)
      have hX : 0 ≤ X := by positivity
      have hB : 0 < B := by
        have hE1 : e + 2 * a + 1 / n ≤ 1 := by linarith only [hκn, hh0, he, ha]
        have hE0 : 0 < e + 2 * a + 1 / n := by linarith only [h, hh0, he, ha]
        have := pow_le_one₀ (n := 2) hE0.le hE1
        rw [hBdef]
        linarith only [hh0, ha0, this]
      have hF : 0 < 21 / 25 + 3 / 2 * ((2 * X + a) / (1 - e ^ 2)) := by positivity
      refine le_of_mul_le_mul_right (h₁.trans ?_) hF
      have h₃ : Num / (2 * B) ≤ ((1 - e ^ 2) * (1027 / 2000 * (21 / 25) * (1 + e ^ 2) - 1 / 2) +
          1027 / 2000 * (3 / 2) * (1 + e ^ 2) * (2 * X + a)) / (1 - e ^ 2) := by
        rw [div_le_div_iff₀ (by linarith only [hB]) hw]
        linarith only [h₂]
      have e₆ : ((1 - e ^ 2) * (1027 / 2000 * (21 / 25) * (1 + e ^ 2) - 1 / 2) +
          1027 / 2000 * (3 / 2) * (1 + e ^ 2) * (2 * X + a)) / (1 - e ^ 2) =
          1027 / 2000 * (1 + e ^ 2) * (21 / 25 + 3 / 2 * ((2 * X + a) / (1 - e ^ 2))) - 1 / 2 := by
        field_simp
        ring
      rw [e₆] at h₃
      linarith only [h₃]
  rcases le_total (1 / 2) p with h₁ | h₁
  · exact main p ⟨h₁, hp.2⟩
  · -- left of `1/2`
    have h₂ := main (1 / 2) ⟨le_rfl, h⟩
    rw [err_eq_zscore hn0 hκ] at h₂
    have e₁ : √(n * (1 / 2 * (1 - 1 / 2))) = √n / 2 := by
      rw [show (n : ℝ) * (1 / 2 * (1 - 1 / 2)) = n * (1 / 2) ^ 2 by ring, sqrt_mul hn.le,
        sqrt_sq (by norm_num)]
      ring
    rw [e₁] at h₂
    have hcE := cE_lower
    rcases h₁.eq_or_lt with rfl | hlt
    · exact main _ ⟨le_rfl, h⟩
    · refine (err_left_mono hk hkn hκ ⟨hp.1, hlt.trans_le h⟩ h₁ h (target_nonneg _) h₂).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      linarith only [sq_nonneg (p - 1 / 2)]

/-! ### Small numbers of trials -/

/-- For `0 < k < n`, `0 < p ≤ κ = k / n`, `κ ≥ 1/2` and `β ≥ 0`, the stated squared central-mass
bound implies `err n k p ≤ β * √(4 * p * (1 - p))`. -/
private lemma err_left_le_mass {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ} (hκ : κ = (k : ℝ) / n)
    (h : 1 / 2 ≤ κ) {p β : ℝ} (hp : p ∈ Ioc 0 κ) (hβ0 : 0 ≤ β)
    (hβ : (25067 / 10000) ^ 2 * n * bmass n k κ ^ 2 ≤ (4 * β) ^ 2) :
    err n k p ≤ β * √(4 * (p * (1 - p))) := by
  have hn0 : 0 < n := by omega
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hκ1 : κ < 1 := by rw [hκ, div_lt_one hn]; exact_mod_cast hkn
  have hv : 0 < p * (1 - p) := mul_pos hp.1 (by linarith [hp.2])
  have hb0 := bmass_pos hkn.le ⟨(by linarith : 0 < κ), hκ1⟩
  have hS : 1 - binomTail n (k + 1) p - cdf (gaussianReal 0 1) (zscore n κ p) ≤
      bmass n k κ / 2 := by
    have hanch := anchor_right hk hkn hκ h
    rcases hp.2.eq_or_lt with rfl | hlt
    · have : zscore n p p = 0 := by simp [zscore]
      rw [this, cdf_gaussianReal_zero]
      linarith
    · rcases left_dichotomy hk hkn hκ (central_mass_le_one hk hkn hκ) ⟨hp.1, hlt⟩ with h' | h'
      · linarith
      · linarith
  rw [err_eq_zscore hn0 hκ]
  have h₁ : √(2 * π) * (√n * bmass n k κ) ≤ 4 * β := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt hn.le]
    refine le_trans ?_ hβ
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ sqrt_two_pi_pos.le sqrt_two_pi_le 2) (by positivity)
  have h₂ : √(n * (p * (1 - p))) = √n * √(4 * (p * (1 - p))) / 2 := by
    rw [sqrt_mul hn.le, sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    ring
  calc _ ≤ √(n * (p * (1 - p))) * (√(2 * π) * (bmass n k κ / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS sqrt_two_pi_pos.le) (sqrt_nonneg _)
    _ = √(2 * π) * (√n * bmass n k κ) * (√(4 * (p * (1 - p))) / 4) := by rw [h₂]; ring
    _ ≤ 4 * β * (√(4 * (p * (1 - p))) / 4) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by ring

/-- For `0 < k < n`, `κ = k / n ≥ 1/2` and `0 < p ≤ κ`, the target holds if
`(25067/10000)² * n * bmass n k κ ^ 2 ≤ (1027/500)²`. -/
private lemma err_left_pair {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ} (hκ : κ = (k : ℝ) / n)
    (h : 1 / 2 ≤ κ)
    (hβ : (25067 / 10000) ^ 2 * n * bmass n k κ ^ 2 ≤ (1027 / 500) ^ 2) {p : ℝ}
    (hp : p ∈ Ioc 0 κ) : err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hκ1 : κ < 1 := by
    rw [hκ, div_lt_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast hkn
  have h₁ := err_left_le_mass hk hkn hκ h (β := 1027 / 2000) hp (by norm_num)
    (hβ.trans_eq (by norm_num))
  have h₂ : √(4 * (p * (1 - p))) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith only [sq_nonneg (p - 1 / 2)]⟩
  linarith only [target_ge_half p, sq_nonneg (2 * p - 1), h₁, h₂]

/-- A lower bound for the scaled normal distribution function `Psi y` when `0 ≤ ξ ≤ y`. -/
private lemma Psi_ge {ξ y : ℝ} (hξ : 0 ≤ ξ) (hy : ξ ≤ y) :
    √(2 * π) / 2 + ξ - ξ ^ 3 / 6 ≤ Psi y := by
  have h := sub_le_sub_of_deriv (f := fun x ↦ x - x ^ 3 / 6) (f' := fun x ↦ 1 - x ^ 2 / 2)
    (g := Psi) (g' := fun x ↦ exp (-(x ^ 2 / 2))) hξ
    (fun x _ ↦ by
      refine ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv ?_
      norm_num
      ring)
    (fun x _ ↦ hasDerivAt_Psi x)
    (fun x _ ↦ by have := Real.add_one_le_exp (-(x ^ 2 / 2)); linarith)
  have h' : ξ - ξ ^ 3 / 6 - (0 - 0 ^ 3 / 6) ≤ Psi ξ - Psi 0 := h
  have e : (0 : ℝ) - 0 ^ 3 / 6 = 0 := by norm_num
  rw [Psi_zero, e] at h'
  linarith [Psi_mono hy]

/-- For `0 < k < n`, `κ = k / n ≥ 1/2` and `0 < p ≤ κ`, the target follows from the stated squared
mass and comparison bounds at `κ` and `1/2 ≤ p₁ ≤ κ`, with `β, ξ, ν ≥ 0`,
`ξ² * n * p₁ * (1 - p₁) ≤ (k - n * p₁)²`, `n ≤ ν²`, `binomTail n (k + 1) p₁ ≤ 1/2` and the stated
Taylor bound at `p₁`. -/
private lemma err_left_pair_split {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ}
    (hκ : κ = (k : ℝ) / n)
    (h : 1 / 2 ≤ κ) {β p₁ ξ ν : ℝ} (hβ0 : 0 ≤ β)
    (hβ : (25067 / 10000) ^ 2 * n * bmass n k κ ^ 2 ≤ (4 * β) ^ 2)
    (hp₁ : p₁ ∈ Icc (1 / 2) κ)
    (hA : β ^ 2 * (4 * (p₁ * (1 - p₁))) ≤ (1027 / 2000 * (1 + (2 * p₁ - 1) ^ 2)) ^ 2)
    (hξ : 0 ≤ ξ) (hξ1 : ξ ^ 2 * (n * (p₁ * (1 - p₁))) ≤ (k - n * p₁) ^ 2)
    (hν : 0 ≤ ν) (hν1 : (n : ℝ) ≤ ν ^ 2)
    (hH : binomTail n (k + 1) p₁ ≤ 1 / 2)
    (hS : ν / 2 * (25067 / 10000 * (1 / 2 - binomTail n (k + 1) p₁) - (ξ - ξ ^ 3 / 6)) ≤
      1027 / 2000) {p : ℝ}
    (hp : p ∈ Ioc 0 κ) : err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn0 : 0 < n := by omega
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hκ1 : κ < 1 := by rw [hκ, div_lt_one hn]; exact_mod_cast hkn
  have ht := target_ge_half p
  rcases le_total p₁ p with h₁ | h₁
  · -- right of `p₁`
    refine (err_left_le_mass hk hkn hκ h hp hβ0 hβ).trans (le_trans ?_ ht)
    have hq : 0 < 1 - p := by linarith [hp.2]
    have h₂ : (1 + (2 * p₁ - 1) ^ 2) ≤ 1 + (2 * p - 1) ^ 2 := by
      have := pow_le_pow_left₀ (show 0 ≤ 2 * p₁ - 1 by linarith [hp₁.1])
        (show 2 * p₁ - 1 ≤ 2 * p - 1 by linarith) 2
      linarith
    have h₃ : 4 * (p * (1 - p)) ≤ 4 * (p₁ * (1 - p₁)) := by
      linarith only [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ p + p₁ - 1 by linarith [hp₁.1])]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by have := hp.1; positivity)]
    calc _ ≤ β ^ 2 * (4 * (p₁ * (1 - p₁))) := mul_le_mul_of_nonneg_left h₃ (sq_nonneg β)
      _ ≤ _ := hA
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h₂ (by norm_num)) 2
  · -- left of `p₁`
    rcases hp.2.eq_or_lt with rfl | hlt
    · have : p₁ = p := le_antisymm hp₁.2 h₁
      subst this
      refine (err_left_le_mass hk hkn hκ h hp hβ0 hβ).trans (le_trans ?_ ht)
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, sq_sqrt (by have := hp.1; have : 0 < 1 - p₁ := by linarith
                               positivity)]
      exact hA
    have hp1 : 0 < p₁ := by linarith [hp₁.1]
    have hq1 : 0 < 1 - p₁ := by linarith [hp₁.2]
    have hσ : 0 < √(n * (p₁ * (1 - p₁))) := sqrt_pos.mpr (by positivity)
    have hz : ξ ≤ zscore n κ p₁ := by
      rw [zscore, le_div_iff₀ hσ]
      apply le_of_sq_le_sq _ (mul_nonneg hn.le (by linarith [hp₁.2]))
      rw [mul_pow, sq_sqrt (by positivity)]
      refine hξ1.trans_eq ?_
      rw [hk']; ring
    have h₂ := Psi_ge hξ hz
    have h₃ : √n ≤ ν := Real.sqrt_le_iff.mpr ⟨hν, hν1⟩
    refine (err_left_mono hk hkn hκ ⟨hp.1, hlt⟩ h₁ hp₁.2
      (show (0 : ℝ) ≤ 1027 / 2000 by norm_num) ?_).trans ?_
    · have h₄ : √(2 * π) * (1 - binomTail n (k + 1) p₁ -
          cdf (gaussianReal 0 1) (zscore n κ p₁)) ≤
          25067 / 10000 * (1 / 2 - binomTail n (k + 1) p₁) - (ξ - ξ ^ 3 / 6) := by
        have h₅ := mul_le_mul_of_nonneg_right sqrt_two_pi_le (sub_nonneg.mpr hH)
        have h₆ : √(2 * π) * cdf (gaussianReal 0 1) (zscore n κ p₁) = Psi (zscore n κ p₁) := rfl
        rw [mul_sub, h₆]
        linarith only [h₂, h₅]
      rcases le_total 0 (25067 / 10000 * (1 / 2 - binomTail n (k + 1) p₁) - (ξ - ξ ^ 3 / 6))
        with h₇ | h₇
      · calc _ ≤ √n / 2 * (25067 / 10000 * (1 / 2 - binomTail n (k + 1) p₁) - (ξ - ξ ^ 3 / 6)) :=
              mul_le_mul_of_nonneg_left h₄ (by positivity)
          _ ≤ ν / 2 * (25067 / 10000 * (1 / 2 - binomTail n (k + 1) p₁) - (ξ - ξ ^ 3 / 6)) :=
              mul_le_mul_of_nonneg_right (by linarith only [h₃]) h₇
          _ ≤ _ := hS
      · have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ √n / 2 by positivity) (h₄.trans h₇)
        linarith only [this]
    · linarith only [sq_nonneg (2 * p - 1), ht]

/-- The target holds for `k < n ≤ 11`, `k / n > 61/100` and `0 < p ≤ k / n`. -/
private lemma err_left_small {n k : ℕ} (hkn : k < n) (hn : n ≤ 11) (h : 61 * n < 100 * k)
    {κ : ℝ} (hκ : κ = (k : ℝ) / n) {p : ℝ} (hp : p ∈ Ioc 0 κ) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hk : 0 < k := by omega
  -- the two kinds of pairs, with numerical side conditions
  have whole (h₁ : 1 / 2 ≤ (k : ℝ) / n ∧
      (25067 / 10000) ^ 2 * n * bmass n k (k / n) ^ 2 ≤ (1027 / 500) ^ 2) :
      err n k p ≤ cE * (1 - 2 * (p * (1 - p))) :=
    err_left_pair hk hkn hκ (hκ ▸ h₁.1) (hκ ▸ h₁.2) hp
  have split (β p₁ ξ ν : ℝ) (h₁ : 1 / 2 ≤ (k : ℝ) / n ∧ 0 ≤ β ∧ 0 ≤ ξ ∧ 0 ≤ ν ∧
      (25067 / 10000) ^ 2 * n * bmass n k (k / n) ^ 2 ≤ (4 * β) ^ 2)
      (h₂ : p₁ ∈ Icc (1 / 2) ((k : ℝ) / n) ∧ (n : ℝ) ≤ ν ^ 2 ∧
        β ^ 2 * (4 * (p₁ * (1 - p₁))) ≤ (1027 / 2000 * (1 + (2 * p₁ - 1) ^ 2)) ^ 2 ∧
        ξ ^ 2 * (n * (p₁ * (1 - p₁))) ≤ (k - n * p₁) ^ 2)
      (h₃ : binomTail n (k + 1) p₁ ≤ 1 / 2 ∧
        ν / 2 * (25067 / 10000 * (1 / 2 - binomTail n (k + 1) p₁) - (ξ - ξ ^ 3 / 6)) ≤
          1027 / 2000) : err n k p ≤ cE * (1 - 2 * (p * (1 - p))) :=
    err_left_pair_split hk hkn hκ (hκ ▸ h₁.1) h₁.2.1 (hκ ▸ h₁.2.2.2.2) (hκ ▸ h₂.1) h₂.2.2.1
      h₁.2.2.1 h₂.2.2.2 h₁.2.2.2.1 h₂.2.1 h₃.1 h₃.2 hp
  interval_cases n <;> interval_cases k <;> try omega
  · exact whole (by norm_num [bmass, Nat.choose]) -- `(3, 2)`
  · refine split (529 / 1000) (2 / 3) (7 / 20) 2 ?_ ?_ ?_ -- `(4, 3)`
    all_goals norm_num [bmass, binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  · refine split (287 / 500) (7 / 10) (12 / 25) (56 / 25) ?_ ?_ ?_ -- `(5, 4)`
    all_goals norm_num [bmass, binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  · exact whole (by norm_num [bmass, Nat.choose]) -- `(6, 4)`
  · refine split (617 / 1000) (3 / 4) (47 / 100) (49 / 20) ?_ ?_ ?_ -- `(6, 5)`
    all_goals norm_num [bmass, binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  · refine split (529 / 1000) (2 / 3) (13 / 50) (53 / 20) ?_ ?_ ?_ -- `(7, 5)`
    all_goals norm_num [bmass, binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  · refine split (329 / 500) (3 / 4) (13 / 20) (53 / 20) ?_ ?_ ?_ -- `(7, 6)`
    all_goals norm_num [bmass, binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  · exact whole (by norm_num [bmass, Nat.choose]) -- `(8, 5)`
  · refine split (553 / 1000) (7 / 10) (3 / 10) (283 / 100) ?_ ?_ ?_ -- `(8, 6)`
    all_goals norm_num [bmass, binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  · refine split (697 / 1000) (4 / 5) (53 / 100) (283 / 100) ?_ ?_ ?_ -- `(8, 7)`
    all_goals norm_num [bmass, binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  · exact whole (by norm_num [bmass, Nat.choose]) -- `(9, 6)`
  · refine split (72 / 125) (7 / 10) (1 / 2) 3 ?_ ?_ ?_ -- `(9, 7)`
    all_goals norm_num [bmass, binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  · refine split (733 / 1000) (4 / 5) (33 / 50) 3 ?_ ?_ ?_ -- `(9, 8)`
    all_goals norm_num [bmass, binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  · refine split (529 / 1000) (2 / 3) (11 / 50) (317 / 100) ?_ ?_ ?_ -- `(10, 7)`
    all_goals norm_num [bmass, binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  · refine split (599 / 1000) (3 / 4) (9 / 25) (317 / 100) ?_ ?_ ?_ -- `(10, 8)`
    all_goals norm_num [bmass, binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  · refine split (96 / 125) (4 / 5) (79 / 100) (317 / 100) ?_ ?_ ?_ -- `(10, 9)`
    all_goals norm_num [bmass, binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  · exact whole (by norm_num [bmass, Nat.choose]) -- `(11, 7)`
  · refine split (109 / 200) (2 / 3) (21 / 50) (83 / 25) ?_ ?_ ?_ -- `(11, 8)`
    all_goals norm_num [bmass, binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  · refine split (621 / 1000) (3 / 4) (13 / 25) (83 / 25) ?_ ?_ ?_ -- `(11, 9)`
    all_goals norm_num [bmass, binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  · refine split (401 / 500) (4 / 5) (9 / 10) (83 / 25) ?_ ?_ ?_ -- `(11, 10)`
    all_goals norm_num [bmass, binomTail, Finset.sum_Icc_succ_top, Nat.choose]

/-- The target holds for `0 < p ≤ k / n`, `0 < k < n`. -/
lemma err_left {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ p : ℝ} (hκ : κ = (k : ℝ) / n)
    (hp : p ∈ Ioc 0 κ) : err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rcases le_or_gt n (2 * k) with h2 | h2
  · have hκ2 : 1 / 2 ≤ κ := by
      rw [hκ, div_le_div_iff₀ (by norm_num) hn]
      have : (n : ℝ) ≤ 2 * k := by exact_mod_cast h2
      linarith
    rcases le_or_gt 12 n with h12 | h12
    · exact err_left_high hk hkn hκ hκ2 h12 hp
    · rcases le_or_gt (100 * k) (61 * n) with h61 | h61
      · refine err_left_of_mid hk hkn hκ hκ2 ?_ hp
        rw [hκ, div_le_div_iff₀ hn (by norm_num)]
        have : 100 * (k : ℝ) ≤ 61 * n := by exact_mod_cast h61
        linarith
      · exact err_left_small hkn (by omega) h61 hκ hp
  · refine err_left_of_le_half hk hkn hκ ?_ hp
    rw [hκ, div_le_div_iff₀ hn (by norm_num)]
    have : 2 * (k : ℝ) ≤ n := by exact_mod_cast h2.le
    linarith

/-! ### The end points -/

private lemma cert_bottom_one_a {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    0 ≤ 1027 / 1000 * (1 + w ^ 4) - (w * (25067 / 20000 * (1 - w ^ 2)) + w * (1 + w ^ 2) * (w -
      w ^ 3 / 6 + w ^ 5 / 40)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 - w := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = w := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  calc 0 ≤ 1027 / 1000 * x ^ 8 + y * (139253 / 20000 * x ^ 7 + y * (379651 / 20000 * x ^ 6 + y *
        (5289 / 200 * x ^ 5 + y * (116899 / 6000 * x ^ 4 + y * (16687 / 2400 * x ^ 3 + y *
        (76369 / 60000 * x ^ 2 + y * (7673 / 10000 * x + y * (253 / 750)))))))) := by positivity
    _ = _ := by rw [hx, hy]; ring

private lemma cert_bottom_one_b {w : ℝ} (h₀ : 1 ≤ w) (h₁ : w ≤ 3 / 2) :
    0 ≤ 1027 / 1000 * (1 + w ^ 4) - w * (1 + w ^ 2) * (w - w ^ 3 / 6 + w ^ 5 / 40) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 3 / 2 - w := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = w - 1 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  calc 0 ≤ 32384 / 375 * x ^ 8 + y * (77152 / 125 * x ^ 7 + y * (751528 / 375 * x ^ 6 + y *
        (1488592 / 375 * x ^ 5 + y * (2007532 / 375 * x ^ 4 + y * (628554 / 125 * x ^ 3 + y *
        (785187 / 250 * x ^ 2 + y * (144547 / 125 * x + y * (186979 / 1000)))))))) := by positivity
    _ = _ := by rw [hx, hy]; ring

private lemma cert_bottom_two_a {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 3 / 2) :
    0 ≤ 17 / 20 * (1 + w ^ 2 / 2) ^ 2 - (5013 / 2000 * (w * (1 - (1 + w ^ 2 / 2) ^ 2 / 2)) + (1 +
      w ^ 2 / 2) ^ 2 * (w ^ 2 - w ^ 4 / 6 + w ^ 6 / 40)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 3 / 2 - w := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = w := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  calc 0 ≤ 4352 / 295245 * x ^ 10 + y * (847376 / 7381125 * x ^ 9 + y * (298576 / 820125 * x ^ 8 +
        y * (305956 / 492075 * x ^ 7 + y * (1604504 / 2460375 * x ^ 6 + y * (1751111 / 3280500 *
        x ^ 5 + y * (5046353 / 9841500 * x ^ 4 + y * (2494081 / 4920750 * x ^ 3 + y *
        (111613 / 328050 * x ^ 2 + y * (3812243 / 29524500 * x + y *
        (3814807 / 236196000)))))))))) := by positivity
    _ = _ := by rw [hx, hy]; ring

private lemma cert_bottom_two_b {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 3 / 2) :
    0 ≤ 17 / 20 * (1 + w ^ 2 / 2) ^ 2 - (25067 / 10000 * (w * (1 - (1 + w ^ 2 / 2) ^ 2 / 2)) + (1 +
      w ^ 2 / 2) ^ 2 * (w ^ 2 - w ^ 4 / 6 + w ^ 6 / 40)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 3 / 2 - w := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = w := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  calc 0 ≤ 4352 / 295245 * x ^ 10 + y * (4236784 / 36905625 * x ^ 9 + y * (1492784 / 4100625 *
        x ^ 8 + y * (1529564 / 2460375 * x ^ 7 + y * (8020336 / 12301875 * x ^ 6 + y *
        (8752249 / 16402500 * x ^ 5 + y * (25226527 / 49207500 * x ^ 4 + y * (12470879 / 24603750 *
        x ^ 3 + y * (558167 / 1640250 * x ^ 2 + y * (19066237 / 147622500 * x + y *
        (19081763 / 1180980000)))))))))) := by positivity
    _ = _ := by rw [hx, hy]; ring

private lemma one_sub_cdf_le {x : ℝ} (hx : 0 ≤ x) :
    1 - cdf (gaussianReal 0 1) x ≤ exp (-(x ^ 2 / 2)) / 2 := by
  have h := gaussianReal_Ioi_le_half_exp hx
  have e₁ : 1 - cdf (gaussianReal 0 1) x = (gaussianReal 0 1).real (Ioi x) := by
    rw [cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [e₁, Measure.real, show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- For `n > 0` and `0 < p < 1`, the target holds at the largest lattice point `k = n`. -/
lemma err_top {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    err n n p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  have hw : 0 < n * (p * (1 - p)) := mul_pos hn' (mul_pos hp.1 hq)
  have hσ : 0 < √(n * (p * (1 - p))) := sqrt_pos.mpr hw
  have hσ2 : √(n * (p * (1 - p))) ^ 2 = n * (p * (1 - p)) := sq_sqrt hw.le
  obtain ⟨x, hx⟩ : ∃ x, x = ((n : ℝ) - n * p) / √(n * (p * (1 - p))) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact div_nonneg (by nlinarith) hσ.le
  have hσx : √(n * (p * (1 - p))) = p * x := by
    rw [hx, mul_div_assoc', eq_div_iff hσ.ne', ← sq, hσ2]
    ring
  have h₁ := one_sub_cdf_le hx0
  have h₂ : err n n p = p * x * (√(2 * π) * (1 - cdf (gaussianReal 0 1) x)) := by
    rw [err, binomTail_of_lt (Nat.lt_succ_self n), ← hx, hσx, Psi]
    ring
  -- `x e^{-x²/2} ≤ e^{-1/2}`
  have h₃ : x * exp (-(x ^ 2 / 2)) ≤ 6066 / 10000 := by
    have h₄ : x ≤ exp ((x ^ 2 - 1) / 2) := by
      have := Real.add_one_le_exp ((x ^ 2 - 1) / 2)
      linarith only [sq_nonneg (x - 1), this]
    have h₅ : exp ((x ^ 2 - 1) / 2) * exp (-(x ^ 2 / 2)) = exp (-(1 / 2)) := by
      rw [← exp_add]; congr 1; ring
    have h₆ : exp (-(1 / 2 : ℝ)) ≤ 6066 / 10000 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      have h₇ : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
      apply le_of_sq_le_sq _ (exp_pos _).le
      rw [h₇]
      have := Real.exp_one_gt_d9
      norm_num
      linarith
    calc _ ≤ exp ((x ^ 2 - 1) / 2) * exp (-(x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right h₄ (exp_pos _).le
      _ ≤ _ := by rw [h₅]; exact h₆
  have h₄ : err n n p ≤ p * (7604 / 10000) := by
    rw [h₂]
    have h₅ : √(2 * π) * (1 - cdf (gaussianReal 0 1) x) ≤
        25067 / 10000 * (exp (-(x ^ 2 / 2)) / 2) :=
      mul_le_mul sqrt_two_pi_le h₁ (sub_nonneg.mpr (cdf_le_one _ _)) (by norm_num)
    have h₆ := mul_le_mul_of_nonneg_left h₅ (mul_nonneg hp.1.le hx0)
    have h₇ := mul_le_mul_of_nonneg_left h₃ hp.1.le
    linarith [hp.1]
  have ht := target_ge_half p
  linarith only [sq_nonneg (p - 137 / 200), hq, h₄, ht]

private lemma sqrt_two_pi_ge : 25065 / 10000 ≤ √(2 * π) := by
  apply Real.le_sqrt_of_sq_le
  have := Real.pi_gt_d4
  norm_num
  linarith

private lemma second_order_le_pow {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x / 2) ^ 2 ≤ (1 + x / n) ^ n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have key (a : ℝ) (ha : 0 ≤ a) (m : ℕ) :
      1 + m * a + m * (m - 1) / 2 * a ^ 2 ≤ (1 + a) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      have h₁ := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + a by linarith)
      refine le_trans ?_ h₁
      push_cast
      have h₂ : 0 ≤ (m : ℝ) * (m - 1) / 2 * a ^ 3 := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp
        · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
          have : 0 ≤ (m : ℝ) - 1 := by linarith
          positivity
      linarith
  refine le_trans ?_ (key (x / n) (by positivity) n)
  have e : 1 + n * (x / n) + n * (n - 1) / 2 * (x / n) ^ 2 =
      1 + x + x ^ 2 * ((n - 1) / (2 * n)) := by
    field_simp
  rw [e]
  have h₁ : 1 / 4 ≤ ((n : ℝ) - 1) / (2 * n) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have := mul_le_mul_of_nonneg_left h₁ (sq_nonneg x)
  linarith

/-- For `n > 0` and `0 < p < 1`, the target holds at the smallest lattice point `k = 0`. -/
lemma err_bottom {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    err n 0 p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  have hv : 0 < n * (p * (1 - p)) := mul_pos hn' (mul_pos hp.1 hq)
  have hσ : 0 < √(n * (p * (1 - p))) := sqrt_pos.mpr hv
  have hσ2 : √(n * (p * (1 - p))) ^ 2 = n * (p * (1 - p)) := sq_sqrt hv.le
  obtain ⟨w, hw⟩ : ∃ w, w = n * p / √(n * (p * (1 - p))) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; exact div_pos (mul_pos hn' hp.1) hσ
  have hσw : √(n * (p * (1 - p))) = (1 - p) * w := by
    rw [hw, mul_div_assoc', eq_div_iff hσ.ne', ← sq, hσ2]
    ring
  have hw2 : w ^ 2 * (1 - p) = n * p := by
    rw [hw, div_pow, hσ2]; field_simp
  have hF : 1 - binomTail n 1 p = (1 - p) ^ n := by
    have h := binomTail_eq_mass_add_of_le (Nat.zero_le n) p
    rw [binomTail_zero] at h
    simp at h
    linarith
  have herr : err n 0 p = (1 - p) * (w * (√(2 * π) * (1 - p) ^ n - Psi (-w))) := by
    have hx : (((0 : ℕ) : ℝ) - n * p) / √(n * (p * (1 - p))) = -w := by
      rw [hw, ← neg_div]; congr 1; push_cast; ring
    rw [err, hx, zero_add, hF, hσw]
    ring
  have hPsi0 : 0 ≤ Psi (-w) := mul_nonneg sqrt_two_pi_pos.le (cdf_nonneg _ _)
  have hPsi1 : √(2 * π) / 2 - (w - w ^ 3 / 6 + w ^ 5 / 40) ≤ Psi (-w) := by
    have h := Psi_sub_le_taylor hw0.le
    rw [Psi_zero] at h
    rw [Psi_neg]
    linarith
  -- `1 - p = 1 / (1 + w² / n)`
  have hqw : (1 - p) * (1 + w ^ 2 / n) = 1 := by
    have : w ^ 2 / n * (1 - p) = p := by rw [div_mul_eq_mul_div, hw2]; field_simp
    linarith
  have hT : 1027 / 1000 * (p ^ 2 + (1 - p) ^ 2) ≤ cE * (1 - 2 * (p * (1 - p))) := by
    have e : 1 - 2 * (p * (1 - p)) = p ^ 2 + (1 - p) ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right cE_lower (by positivity)
  rw [herr]
  refine le_trans ?_ hT
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
  · -- one summand
    simp only [Nat.cast_one, div_one, pow_one, one_mul] at hqw hw2 ⊢
    have hpw : p = w ^ 2 * (1 - p) := hw2.symm
    have hT' : p ^ 2 + (1 - p) ^ 2 = (1 - p) * ((1 - p) * (1 + w ^ 4)) := by
      nth_rw 1 [hpw]; ring
    rw [hT', mul_left_comm (1027 / 1000 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ hq.le
    -- multiply by `1 + w²`
    have hw1 : 0 < 1 + w ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ hw1
    have e₁ : 1027 / 1000 * ((1 - p) * (1 + w ^ 4)) * (1 + w ^ 2) = 1027 / 1000 * (1 + w ^ 4) := by
      linear_combination 1027 / 1000 * (1 + w ^ 4) * hqw
    rw [e₁]
    rcases le_total w (3 / 2) with h | h
    · have h₁ : w * (√(2 * π) * (1 - p) - Psi (-w)) * (1 + w ^ 2) ≤
          w * (√(2 * π) / 2 * (1 - w ^ 2)) + w * (1 + w ^ 2) * (w - w ^ 3 / 6 + w ^ 5 / 40) := by
        have h₂ : w * (√(2 * π) * (1 - p) - Psi (-w)) * (1 + w ^ 2) ≤
            w * (√(2 * π) * (1 - p) - (√(2 * π) / 2 - (w - w ^ 3 / 6 + w ^ 5 / 40))) *
              (1 + w ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hw0.le) hw1.le
        refine h₂.trans_eq ?_
        linear_combination w * √(2 * π) * hqw
      refine h₁.trans ?_
      rcases le_total w 1 with h' | h'
      · have h₂ := cert_bottom_one_a hw0.le h'
        have h₃ : √(2 * π) / 2 * (1 - w ^ 2) ≤ 25067 / 20000 * (1 - w ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith only [sqrt_two_pi_le])
            (by nlinarith only [hw0, h'])
        have := mul_le_mul_of_nonneg_left h₃ hw0.le
        linarith only [h₂, this]
      · have h₂ := cert_bottom_one_b h' h
        have h₃ : √(2 * π) / 2 * (1 - w ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [sqrt_two_pi_pos]) (by nlinarith only [h'])
        have := mul_nonpos_of_nonneg_of_nonpos hw0.le h₃
        linarith only [h₂, this]
    · have h₁ : w * (√(2 * π) * (1 - p) - Psi (-w)) * (1 + w ^ 2) ≤ w * (25067 / 10000) := by
        have h₂ : w * (√(2 * π) * (1 - p) - Psi (-w)) * (1 + w ^ 2) ≤
            w * (√(2 * π) * (1 - p)) * (1 + w ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hw0.le) hw1.le
        refine h₂.trans ?_
        have e₂ : w * (√(2 * π) * (1 - p)) * (1 + w ^ 2) = w * √(2 * π) := by
          linear_combination w * √(2 * π) * hqw
        rw [e₂]
        exact mul_le_mul_of_nonneg_left sqrt_two_pi_le hw0.le
      refine h₁.trans ?_
      linarith only [sq_nonneg (w ^ 2 - 9 / 4), sq_nonneg (w - 3 / 2), h]
  · -- at least two summands
    have hTq : 17 / 20 * (1 - p) ≤ 1027 / 1000 * (p ^ 2 + (1 - p) ^ 2) := by
      linarith only [sq_nonneg (1 - p - 707 / 1000), hq]
    refine le_trans ?_ hTq
    rw [mul_comm (17 / 20 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ hq.le
    have hB : 0 < 1 + w ^ 2 / 2 := by positivity
    have hFw : (1 - p) ^ n * (1 + w ^ 2 / 2) ^ 2 ≤ 1 := by
      have h₁ := second_order_le_pow hn2 (sq_nonneg w)
      calc _ ≤ (1 - p) ^ n * (1 + w ^ 2 / n) ^ n :=
            mul_le_mul_of_nonneg_left h₁ (pow_nonneg hq.le n)
        _ = 1 := by rw [← mul_pow, hqw, one_pow]
    refine le_of_mul_le_mul_right ?_ (pow_pos hB 2)
    have h₁ := mul_le_mul_of_nonneg_left hFw (mul_nonneg hw0.le sqrt_two_pi_pos.le)
    rcases le_total w (3 / 2) with h | h
    · have h₂ : w * (√(2 * π) * (1 - p) ^ n - Psi (-w)) * (1 + w ^ 2 / 2) ^ 2 ≤
          √(2 * π) * (w * (1 - (1 + w ^ 2 / 2) ^ 2 / 2)) +
            (1 + w ^ 2 / 2) ^ 2 * (w ^ 2 - w ^ 4 / 6 + w ^ 6 / 40) := by
        have h₃ : w * (√(2 * π) * (1 - p) ^ n - Psi (-w)) * (1 + w ^ 2 / 2) ^ 2 ≤
            w * (√(2 * π) * (1 - p) ^ n - (√(2 * π) / 2 - (w - w ^ 3 / 6 + w ^ 5 / 40))) *
              (1 + w ^ 2 / 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hPsi1]) hw0.le)
            (by positivity)
        linarith only [h₁, h₃]
      refine h₂.trans ?_
      have z₁ := cert_bottom_two_a hw0.le h
      have z₂ := cert_bottom_two_b hw0.le h
      rcases le_total 0 (w * (1 - (1 + w ^ 2 / 2) ^ 2 / 2)) with h' | h'
      · have := mul_le_mul_of_nonneg_right sqrt_two_pi_le h'
        linarith only [z₂, this]
      · have := mul_le_mul_of_nonpos_right sqrt_two_pi_ge h'
        norm_num at z₁ this ⊢
        linarith only [z₁, this]
    · have h₂ : w * (√(2 * π) * (1 - p) ^ n - Psi (-w)) * (1 + w ^ 2 / 2) ^ 2 ≤
          w * √(2 * π) := by
        have h₃ : 0 ≤ w * Psi (-w) * (1 + w ^ 2 / 2) ^ 2 := by positivity
        linarith only [h₁, h₃]
      refine h₂.trans ?_
      have h₃ := mul_le_mul_of_nonneg_left sqrt_two_pi_le hw0.le
      linarith only [sq_nonneg (w ^ 2 - 9 / 4), sq_nonneg (w - 3 / 2), h, h₃]

end BerryEsseenWanted.SchulzBernoulliOptimum.Internal
