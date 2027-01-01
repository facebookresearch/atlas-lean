/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.ExplicitFormula
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.ZeroSum
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.ContourShift
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.PrimePowers
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Primes between consecutive 155th powers: the range `n ≥ 1316`

For `n ≥ 1316` there is a prime strictly between `n ^ 155` and `(n + 1) ^ 155`
(`exists_prime_between_pow_155_of_1316_le'`). With `x = n ^ 155` and
`δ = 155 log (1 + 1 / n) / 2`, the zero sum of the smoothed explicit formula with the triangle
weight is at most half of the main term `x (e ^ δ - 1) ^ 2`, and the left-line term and the
contribution of proper prime powers are each at most an eighth of it.
-/

namespace MetaMathlibExt

open Real

/-- The step `155 log (1 + 1/n) / 2`. For `n ≥ 1` this is half the logarithmic width of
`(n ^ 155, (n + 1) ^ 155)`. The value at `n = 0` is zero by the convention `1 / 0 = 0`. -/
private noncomputable def powDelta (n : ℕ) : ℝ := 155 * Real.log (1 + 1 / (n : ℝ)) / 2

/-- The main term `x (e ^ δ - 1) ^ 2` of the smoothed sum for `x = n ^ 155` and `δ = powDelta n`. -/
private noncomputable def powMain (n : ℕ) : ℝ :=
  (n : ℝ) ^ 155 * (Real.exp (powDelta n) - 1) ^ 2

/-- For `n ≥ 1316`, the sum of the norms of `smoothKernel (n ^ 155) (powDelta n) 1` over
zeta zeros with positive real part, counted with multiplicity, is at most `powMain n / 2`. -/
private theorem zero_sum_le {n : ℕ} (hn : 1316 ≤ n) :
    ∑' ρ : positiveReZetaZeros, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
        ‖smoothKernel ((n : ℝ) ^ 155) (powDelta n) 1 ρ‖ ≤ 1 / 2 * powMain n :=
  zero_sum_bound hn

/-- For `n ≥ 1316` and `δ = powDelta n`, the left-line error bound
`100 δ (1 + log (3 + 2/δ)) / n ^ 155` is at most `powMain n / 8`. -/
private theorem left_term_le {n : ℕ} (hn : 1316 ≤ n) :
    100 * powDelta n ^ 1 * (1 + Real.log (3 + 2 / powDelta n)) / (n : ℝ) ^ 155 ≤
      1 / 8 * powMain n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn' : (1316 : ℝ) ≤ n := by exact_mod_cast hn
  have hy : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr hn0
  have hlog_le : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 1 / (n : ℝ))
    linarith
  have hlog_ge : 1 / ((n : ℝ) + 1) ≤ Real.log (1 + 1 / (n : ℝ)) := by
    have h := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + 1 / (n : ℝ))
    have he : 1 - (1 + 1 / (n : ℝ))⁻¹ = 1 / ((n : ℝ) + 1) := by field_simp; ring
    linarith
  have hδ0 : 0 < powDelta n := by
    unfold powDelta; have := Real.log_pos (by linarith : (1 : ℝ) < 1 + 1 / (n : ℝ)); positivity
  have hδle : powDelta n ≤ 1 / 10 := by
    unfold powDelta
    have h1 : 1 / (n : ℝ) ≤ 1 / 1316 := one_div_le_one_div_of_le (by norm_num) hn'
    nlinarith
  have hδge : 1 / (n : ℝ) ≤ powDelta n := by
    unfold powDelta
    have h1 : 1 / (n : ℝ) ≤ 155 / 2 * (1 / ((n : ℝ) + 1)) := by
      rw [div_le_iff₀ hn0]
      field_simp
      nlinarith
    nlinarith
  have hexp : powDelta n ≤ Real.exp (powDelta n) - 1 := by
    have := Real.add_one_le_exp (powDelta n); linarith
  have hlog3 : Real.log (3 + 2 / powDelta n) ≤ 2 + 2 / powDelta n := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 3 + 2 / powDelta n)
    linarith
  have hx1 : (1 : ℝ) ≤ (n : ℝ) ^ 155 := one_le_pow₀ (by linarith)
  have hx0 : (0 : ℝ) < (n : ℝ) ^ 155 := by linarith
  have hxbig : 2000 * (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 155) ^ 2 := by
    have h3 : (2000 : ℝ) ≤ (n : ℝ) ^ 308 :=
      calc (2000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        _ ≤ (n : ℝ) ^ 308 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc 2000 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 308 * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = ((n : ℝ) ^ 155) ^ 2 := by ring
  have hL : 100 * powDelta n ^ 1 * (1 + Real.log (3 + 2 / powDelta n)) ≤ 230 := by
    rw [pow_one]
    have h1 : 100 * powDelta n * (1 + Real.log (3 + 2 / powDelta n)) ≤
        100 * powDelta n * (3 + 2 / powDelta n) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 100 * powDelta n * (3 + 2 / powDelta n) = 300 * powDelta n + 200 := by
      field_simp; ring
    linarith
  have hR : (n : ℝ) ^ 155 * (1 / (n : ℝ)) ^ 2 ≤ powMain n := by
    unfold powMain
    gcongr
    linarith
  have hA : 100 * powDelta n ^ 1 * (1 + Real.log (3 + 2 / powDelta n)) / (n : ℝ) ^ 155 ≤
      230 / (n : ℝ) ^ 155 := div_le_div_of_nonneg_right hL hx0.le
  have hB : 230 / (n : ℝ) ^ 155 ≤ (n : ℝ) ^ 155 * (1 / (n : ℝ)) ^ 2 / 8 := by
    rw [div_le_div_iff₀ hx0 (by norm_num)]
    have he : (n : ℝ) ^ 155 * (1 / (n : ℝ)) ^ 2 * (n : ℝ) ^ 155 =
        ((n : ℝ) ^ 155) ^ 2 / (n : ℝ) ^ 2 := by field_simp
    rw [he, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- For real `x` and `δ > 0`, if `smoothedPsi x δ 1` exceeds the sum with the prime terms
removed, some prime `p` has positive weight `splineWeight δ 1 (log p - log x)`. -/
private theorem exists_prime_weight_pos {x δ : ℝ} (hδ : 0 < δ)
    (h : ∑' m : ℕ, (if m.Prime then 0 else ArithmeticFunction.vonMangoldt m) *
        splineWeight δ 1 (Real.log m - Real.log x) < smoothedPsi x δ 1) :
    ∃ p : ℕ, p.Prime ∧ 0 < splineWeight δ 1 (Real.log p - Real.log x) := by
  by_contra hne
  push Not at hne
  have hfun : (fun m : ℕ => ArithmeticFunction.vonMangoldt m *
        splineWeight δ 1 (Real.log m - Real.log x)) =
      fun m : ℕ => (if m.Prime then 0 else ArithmeticFunction.vonMangoldt m) *
        splineWeight δ 1 (Real.log m - Real.log x) := by
    funext m
    by_cases hm : m.Prime
    · have h0 := splineWeight_nonneg hδ.le 1 (Real.log m - Real.log x)
      simp [hm, le_antisymm (hne m hm) h0]
    · simp [hm]
  unfold smoothedPsi at h
  rw [hfun] at h
  exact lt_irrefl _ h

/-- If `δ > 0` and `splineWeight δ 1 v > 0`, then `0 < v < 2 δ`. -/
public theorem lt_of_splineWeight_one_pos {δ v : ℝ} (hδ : 0 < δ)
    (h : 0 < splineWeight δ 1 v) : 0 < v ∧ v < 2 * δ := by
  have hmem : v ∈ Set.Icc 0 ((((1 : ℕ) : ℝ) + 1) * δ) := by
    by_contra hv
    rw [splineWeight_eq_zero hδ.le 1 hv] at h
    exact lt_irrefl _ h
  obtain ⟨h0, h2⟩ := hmem
  norm_num at h2
  have hzero : ∀ w : ℝ, (∀ᵐ u ∂MeasureTheory.volume, u ∈ Set.uIoc 0 δ →
      splineWeight δ 0 (w - u) = 0) → splineWeight δ 1 w = 0 := by
    intro w hw
    change (∫ u in (0 : ℝ)..δ, splineWeight δ 0 (w - u)) = 0
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) hw]
    simp
  refine ⟨lt_of_le_of_ne h0 ?_, lt_of_le_of_ne (by linarith) ?_⟩
  · rintro rfl
    refine absurd (hzero 0 (Filter.Eventually.of_forall fun u hu => ?_)) h.ne'
    rw [Set.uIoc_of_le hδ.le] at hu
    simp only [splineWeight]
    exact Set.indicator_of_notMem (fun hm => by have := hm.1; linarith [hu.1]) _
  · rintro rfl
    have hae : ∀ᵐ u ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), u ≠ δ := by
      rw [MeasureTheory.ae_iff]
      simp
    refine absurd (hzero (2 * δ) (hae.mono fun u hne hu => ?_)) h.ne'
    rw [Set.uIoc_of_le hδ.le] at hu
    simp only [splineWeight]
    have hlt : u < δ := lt_of_le_of_ne hu.2 hne
    exact Set.indicator_of_notMem (fun hm => by have := hm.2; linarith) _

/-- For `n ≥ 1316`, the nonprime terms of `smoothedPsi (n ^ 155) (powDelta n) 1` contribute
at most `powMain n / 8`. -/
private theorem prime_power_part_le {n : ℕ} (hn : 1316 ≤ n) :
    ∑' m : ℕ, (if m.Prime then 0 else ArithmeticFunction.vonMangoldt m) *
        splineWeight (powDelta n) 1 (Real.log m - Real.log ((n : ℝ) ^ 155)) ≤
      1 / 8 * powMain n := by
  exact prime_power_part_bound hn

/-- For `n ≥ 1316` there is a prime `p` with `n ^ 155 < p < (n + 1) ^ 155`. -/
public theorem exists_prime_between_pow_155_of_1316_le' (n : ℕ) (hn : 1316 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 155 < p ∧ p < (n + 1) ^ 155 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hx1 : (1 : ℝ) < (n : ℝ) ^ 155 := one_lt_pow₀ hn1 (by norm_num)
  have hx0 : (0 : ℝ) < (n : ℝ) ^ 155 := by linarith
  have hlog : 0 < Real.log (1 + 1 / (n : ℝ)) :=
    Real.log_pos (by have := one_div_pos.mpr hn0; linarith)
  have hδ : 0 < powDelta n := by unfold powDelta; positivity
  have hE := abs_smoothedPsi_sub_le hx1 hδ (k := 1) le_rfl
  have hZ := zero_sum_le hn
  have hL := left_term_le hn
  have hP := prime_power_part_le hn
  have hM : 0 < powMain n := by
    unfold powMain
    have := Real.add_one_lt_exp hδ.ne'
    have h1 : 0 < Real.exp (powDelta n) - 1 := by linarith
    positivity
  have hS : (1 / 4 : ℝ) * powMain n ≤ smoothedPsi ((n : ℝ) ^ 155) (powDelta n) 1 := by
    have h := (abs_le.mp hE).1
    unfold powMain at hZ hL hP hM ⊢
    norm_num at h hL ⊢
    linarith
  obtain ⟨p, hp, hw⟩ := exists_prime_weight_pos hδ (by linarith)
  obtain ⟨hlo, hhi⟩ := lt_of_splineWeight_one_pos hδ hw
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  refine ⟨p, hp, ?_, ?_⟩
  · have h := (Real.lt_log_iff_exp_lt hp0).mp (by linarith : Real.log ((n : ℝ) ^ 155) < Real.log p)
    rw [Real.exp_log hx0] at h
    exact_mod_cast h
  · have h2 : Real.log p < Real.log ((n : ℝ) ^ 155) + 2 * powDelta n := by linarith
    have he : Real.log ((n : ℝ) ^ 155) + 2 * powDelta n = Real.log (((n : ℝ) + 1) ^ 155) := by
      have hpos : (0 : ℝ) < 1 + 1 / (n : ℝ) := by positivity
      rw [Real.log_pow, Real.log_pow, powDelta]
      have : (n : ℝ) + 1 = n * (1 + 1 / (n : ℝ)) := by field_simp
      rw [this, Real.log_mul hn0.ne' hpos.ne']
      push_cast
      ring
    rw [he] at h2
    have h3 := (Real.log_lt_log_iff hp0 (by positivity)).mp h2
    exact_mod_cast h3

end MetaMathlibExt
