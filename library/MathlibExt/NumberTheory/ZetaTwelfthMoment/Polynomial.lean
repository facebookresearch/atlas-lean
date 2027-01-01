/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Stopping
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Twelfth moment of the smooth alternating polynomial

For fixed `B` and `L = 1 + log (512 T)`, the proof verifies `(2 B L²)⁶ ≤ T` for all
sufficiently large `T`, as required by `stopped_moment`.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Real Filter

private lemma eventual_logScale : ∀ᶠ T : ℝ in atTop, 1 ≤ T ∧ logScale T ≤ 2 * log T := by
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1 + log 512))] with T hT ht
  refine ⟨hT, ?_⟩
  unfold logScale
  rw [log_mul (by norm_num) (by linarith)]
  linarith

private lemma dominated (D : ℝ) (n : ℕ) : ∀ᶠ T : ℝ in atTop, D * logScale T ^ n ≤ T := by
  have he := ((isLittleO_log_rpow_rpow_atTop (n : ℝ) (by norm_num : (0 : ℝ) < 1)).const_mul_left
    (|D| * 2 ^ n)).eventuallyLE
  filter_upwards [eventual_logScale, he] with T hT ht
  have h1 := one_le_logScale hT.1
  have h2 := hT.2
  have h0 := zero_lt_one.trans_le hT.1
  simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs, abs_of_pos h0] at ht
  calc
    _ ≤ |D| * (2 * log T) ^ n := by gcongr; exact le_abs_self _
    _ = |D| * 2 ^ n * log T ^ n := by ring
    _ ≤ _ := (le_abs_self _).trans ht

/-- **Twelfth moment of the smoothed alternating polynomial.** Let `χ` be the smooth cutoff
`cutoff` equal to one on `[-1,1]` and zero outside `[-2,2]`. Put
$P_T(t)=\sum_{1\le n\le 64T}(-1)^n\chi(n/(32T))n^{-1/2}\exp(it\log n)$.
There are real constants `C` and `T₀` such that for every real `T ≥ T₀`,
$\int_{T/2}^{3T}|P_T(t)|^{12}\,dt\le CT^2(\log T)^{16}$. -/
public theorem polynomial_twelfth_moment_le_log :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      (∫ t in T / 2..3 * T, ‖polynomial T t‖ ^ 12) ≤ C * T ^ 2 * Real.log T ^ 16 := by
  obtain ⟨B, C, K, hB, hC, hK, h⟩ := stopped_moment
  have hb : 0 < B := by linarith
  refine ⟨K * 2 ^ 16, eventually_atTop.mp ?_⟩
  filter_upwards [eventual_logScale, dominated (2 * B) 2, dominated ((2 * B) ^ 6) 12,
    dominated (64 * C) 4, eventually_ge_atTop (2 : ℝ)] with T ht h1 h2 h3 ht'
  have ht0 := zero_lt_one.trans_le ht.1
  have hl := one_le_logScale ht.1
  have hmin : B * logScale T ^ 2 ≤ T / 2 := by linarith
  have hs : (2 * B * logScale T ^ 2) ^ 6 ≤ T := by
    rw [mul_pow, ← pow_mul]
    exact h2
  have hx : C * T ^ 2 * logScale T ^ 4 < (T / 2) ^ 6 := by
    have hlt : T < T ^ 4 := by
      exact lt_of_le_of_lt (le_refl _) (by simpa using
        (pow_lt_pow_right₀ (show 1 < T by linarith) (by decide : 1 < (4 : ℕ))))
    linarith only [mul_lt_mul_of_pos_right (h3.trans_lt hlt) (sq_pos_of_pos ht0)]
  refine (h T ht.1 hmin hs hx).trans ?_
  have hh := pow_le_pow_left₀ (zero_le_one.trans hl) ht.2 16
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ K * T ^ 2)).trans_eq (by ring)

end MetaMathlibExt.ZetaTwelfthMoment
