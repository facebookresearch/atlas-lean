/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Twelfth moment of the Riemann zeta function

The dyadic bound follows from the corresponding estimate for the smooth alternating
polynomial. Above a fixed height, at most `3 log T` dyadic intervals suffice to reach `T`.
The integral below that height contributes a constant.
-/

namespace MetaMathlibExt

open Complex Filter Finset ZetaTwelfthMoment

private lemma sum_heights {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {C U : ℝ} (hC : 0 < C)
    (h : ∀ T : ℝ, U ≤ T → (∫ t in T..2 * T, f t) ≤ C * T ^ 2 * Real.log T ^ 16) :
    ∃ K T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → (∫ t in (1 : ℝ)..T, f t) ≤ K * T ^ 2 * Real.log T ^ 17 := by
  obtain ⟨V, hv⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1))
  let a := max U (max 1 V)
  let b (i : ℕ) := (2 : ℝ) ^ i * a
  have ha : 1 ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have hu : U ≤ a := le_max_left _ _
  have hav : V ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  have ha0 := zero_lt_one.trans_le ha
  let J := ∫ x in (1 : ℝ)..a, f x
  refine ⟨|J| + 3 * C, a, ?_⟩
  intro T hT
  have ht := ha.trans hT
  have ht0 := ha0.trans_le hT
  have hl : 1 ≤ Real.log T := hv T (hav.trans hT)
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div ha0).mpr hT) (by norm_num : (1 : ℝ) < 2)
  rw [le_div_iff₀ ha0] at hk
  rw [div_lt_iff₀ ha0] at hk'
  have hklog : (↑(k + 1 : ℕ) : ℝ) ≤ 3 * Real.log T := by
    have h2 : 1 / 2 ≤ Real.log 2 := by
      convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1
      norm_num
    have he := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ k)
      ((le_mul_of_one_le_right (by positivity) ha).trans hk)
    rw [Real.log_pow] at he
    push_cast
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k)]
  have hi (i : ℕ) (_ : i < k + 1) :=
    hc.intervalIntegrable (μ := MeasureTheory.volume) (b i) (b (i + 1))
  have hs : (∫ t in a..b (k + 1), f t) ≤ 3 * C * T ^ 2 * Real.log T ^ 17 := by
    have he := intervalIntegral.sum_integral_adjacent_intervals (a := b) hi
    rw [show b 0 = a by simp [b]] at he
    rw [← he]
    refine (sum_le_card_nsmul _ _ (C * T ^ 2 * Real.log T ^ 16) ?_).trans ?_
    · intro i him
      have hia : a ≤ b i := le_mul_of_one_le_left ha0.le (one_le_pow₀ (by norm_num))
      have hit : b i ≤ T := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
        (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_of_lt_succ (mem_range.mp him))) ha0.le).trans hk
      have hi0 := ha0.trans_le hia
      have hil := Real.log_nonneg (ha.trans hia)
      rw [show b (i + 1) = 2 * b i by unfold b; rw [pow_succ]; ring]
      refine (h (b i) (hu.trans hia)).trans ?_
      gcongr
    · rw [nsmul_eq_mul, card_range]
      exact (mul_le_mul_of_nonneg_right hklog
        (by positivity : 0 ≤ C * T ^ 2 * Real.log T ^ 16)).trans_eq (by ring)
  have hi' : J ≤ |J| * T ^ 2 * Real.log T ^ 17 := by
    exact (le_abs_self J).trans ((le_mul_of_one_le_right (abs_nonneg J) (one_le_pow₀ ht)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)))
  refine (intervalIntegral.integral_mono_interval le_rfl ht (le_of_lt hk')
    (Eventually.of_forall hn) (hc.intervalIntegrable _ _)).trans ?_
  change (∫ t in (1 : ℝ)..b (k + 1), f t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 1 a)
    (hc.intervalIntegrable a (b (k + 1)))]
  exact (add_le_add hi' hs).trans_eq (by ring)

/-- **Heath-Brown's twelfth moment bound with the logarithmic factor.** There are constants $C$
and $T_0$ such that for every real $T \ge T_0$,
$$\int_1^T |\zeta(1/2 + it)|^{12} \, dt \le C T^2 (\log T)^{17}.$$

Source: M. S. Datt, Ekta Soni, and A. Sankaranarayanan, *On the Asymptotic Formula for the
Gcd-Sum Function*, INTEGERS 26 (2026), Article A70, Lemma 4 (`integers-2026-A70-lem-4`). -/
public theorem riemannZeta_twelfth_moment_le_log :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∫ t in (1 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 12 ≤ C * T ^ 2 * Real.log T ^ 17 := by
  obtain ⟨C, U, hC, h⟩ := critical_dyadic
  exact sum_heights continuous_critical (fun _ ↦ by positivity) hC h

end MetaMathlibExt
