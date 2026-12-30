/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.ExtremalSequence
public import MathlibExt.Analysis.Complex.ValueDistribution.LocalLimit
public import Mathlib.Analysis.Complex.ValueDistribution.Cartan

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Limit functions of a meromorphic function with extremal deficiency sum

Let `F` be a meromorphic function whose finite values have deficiency sum two and `r k` a sequence
of radii of controlled growth. Along an ultrafilter the functions
`-log ‖F' (r k * exp P)‖ / T (r k)` and `-log ‖F (r k * exp P) - b‖ / T (r k)` converge in `L¹` on
discs. The limits `v` and `u b` are non-negative, `min (u b) (u c) = 0` almost everywhere for
`b ≠ c`, and the sums of the `u b` over finite sets are at most `v`. Their integrals over boxes are
compared with those of the characteristic function.
-/

@[expose] public section

open MeasureTheory Metric Real Set Filter Topology MeromorphicOn

namespace ValueDistribution

theorem neg_posLog_le_normLog {g : ℂ → ℂ} {T : ℝ} (hT : 0 < T) (z : ℂ) :
    -(log⁺ ‖g z‖ / T) ≤ normLog g T z := by
  rw [normLog, div_eq_inv_mul, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hT.le)
  rw [← Real.posLog_sub_posLog_inv]
  linarith [Real.posLog_nonneg (x := ‖g z‖⁻¹)]

theorem normLog_le_posLog {g : ℂ → ℂ} {T : ℝ} (hT : 0 < T) (z : ℂ) :
    normLog g T z ≤ log⁺ ‖g z‖⁻¹ / T := by
  rw [normLog, div_eq_inv_mul, ← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hT.le)
  rw [← Real.posLog_sub_posLog_inv]
  linarith [Real.posLog_nonneg (x := ‖g z‖)]

-- A point cannot be close to two different points.
theorem min_posLog_inv_le {b c : ℂ} (hbc : b ≠ c) (w : ℂ) :
    min (log⁺ ‖w - b‖⁻¹) (log⁺ ‖w - c‖⁻¹) ≤ log⁺ (2 / ‖b - c‖) := by
  have h0 : 0 < ‖b - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hbc)
  have h1 : ‖b - c‖ ≤ ‖w - b‖ + ‖w - c‖ := by
    have h2 := norm_sub_le (w - c) (w - b)
    rw [sub_sub_sub_cancel_left] at h2
    linarith
  have h3 (a : ℂ) (ha : ‖b - c‖ / 2 ≤ ‖w - a‖) : log⁺ ‖w - a‖⁻¹ ≤ log⁺ (2 / ‖b - c‖) := by
    refine Real.posLog_le_posLog (neg_one_lt_zero.le.trans (by positivity)) ?_
    rw [← inv_div]
    exact inv_anti₀ (by positivity) ha
  rcases le_total (‖b - c‖ / 2) ‖w - b‖ with h | h
  · exact (min_le_left _ _).trans (h3 b h)
  · exact (min_le_right _ _).trans (h3 c (by linarith))

theorem posLog_norm_sub_le (w b : ℂ) :
    log⁺ ‖w - b‖ ≤ log⁺ ‖w‖ + (log⁺ ‖b‖ + Real.log 2) := by
  have := Real.posLog_norm_add_le w (-b)
  rw [← sub_eq_add_neg, norm_neg] at this
  linarith

namespace IsExtremalSequence

variable {F : ℂ → ℂ} {ρ : ℝ} {r : ℕ → ℝ}

/-- The normalised functions `-log ‖F'‖ / T (r k)` in the exponential coordinate. -/
noncomputable def heightSeq (F : ℂ → ℂ) (r : ℕ → ℝ) (k : ℕ) : ℂ → ℝ :=
  normLog (expPull (deriv F) (r k)) (characteristic F ⊤ (r k))

/-- The normalised functions `-log ‖F - b‖ / T (r k)` in the exponential coordinate. -/
noncomputable def coordSeq (F : ℂ → ℂ) (r : ℕ → ℝ) (b : ℂ) (k : ℕ) : ℂ → ℝ :=
  normLog (expPull (fun z ↦ F z - b) (r k)) (characteristic F ⊤ (r k))

theorem order_ne_top' (h : IsExtremalSequence F ρ r) (z : ℂ) : meromorphicOrderAt F z ≠ ⊤ := by
  simpa using h.order_ne_top 0 z

theorem deriv_order_ne_top (h : IsExtremalSequence F ρ r) (z : ℂ) :
    meromorphicOrderAt (deriv F) z ≠ ⊤ :=
  meromorphicOrderAt_deriv_ne_top h.meromorphic h.order_ne_top z

theorem integrableOn_posLog (h : IsExtremalSequence F ρ r) {G : ℂ → ℂ} (hG : Meromorphic G)
    (hGo : ∀ z, meromorphicOrderAt G z ≠ ⊤) (k : ℕ) (R : ℝ) :
    IntegrableOn (fun P ↦ log⁺ ‖expPull G (r k) P‖) (closedBall 0 R) := by
  refine Integrable.mono' (integrableOn_log_norm (meromorphic_expPull hG (r k))
    (order_expPull_ne_top hGo (h.radius_pos k)) R).abs
    (measurable_posLog_norm (meromorphic_expPull hG (r k))).aestronglyMeasurable
    (Eventually.of_forall fun P ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg, Real.abs_log_eq_posLog_add_posLog_inv]
  linarith [Real.posLog_nonneg (x := ‖expPull G (r k) P‖⁻¹)]

-- The heights converge along ultrafilters.
theorem exists_tendsto_heightSeq (h : IsExtremalSequence F ρ r) {𝓤 : Ultrafilter ℕ}
    (h𝓤 : (𝓤 : Filter ℕ) ≤ atTop) :
    ∃ v : ℂ → ℝ, Measurable v ∧ TendstoLocL1 (𝓤 : Filter ℕ) (heightSeq F r) v := by
  obtain ⟨v, hv, hvi, hvt⟩ := exists_tendsto_normLog 𝓤
    (g := fun k ↦ expPull (deriv F) (r k)) (T := fun k ↦ characteristic F ⊤ (r k))
    (fun k ↦ meromorphic_expPull h.meromorphic.deriv (r k))
    (fun k ↦ order_expPull_ne_top h.deriv_order_ne_top (h.radius_pos k)) h.characteristic_pos
    (fun R ↦ by
      obtain ⟨C, -, hC⟩ := h.exists_eventually_setIntegral_abs_log_deriv_le R
      exact ⟨C, h𝓤 hC⟩)
    (fun R ↦ by
      obtain ⟨C, -, hC⟩ := h.exists_eventually_sum_abs_divisor_deriv_le R
      exact ⟨C, h𝓤 hC⟩)
  exact ⟨v, hv, fun k ↦ locallyIntegrable_normLog (meromorphic_expPull h.meromorphic.deriv (r k))
    (order_expPull_ne_top h.deriv_order_ne_top (h.radius_pos k)) _, hvi, hvt⟩

-- The coordinates converge along ultrafilters.
theorem exists_tendsto_coordSeq (h : IsExtremalSequence F ρ r) {𝓤 : Ultrafilter ℕ}
    (h𝓤 : (𝓤 : Filter ℕ) ≤ atTop) (b : ℂ) :
    ∃ u : ℂ → ℝ, Measurable u ∧ TendstoLocL1 (𝓤 : Filter ℕ) (coordSeq F r b) u := by
  obtain ⟨v, hv, hvi, hvt⟩ := exists_tendsto_normLog 𝓤
    (g := fun k ↦ expPull (fun z ↦ F z - b) (r k)) (T := fun k ↦ characteristic F ⊤ (r k))
    (fun k ↦ meromorphic_expPull (h.meromorphic_sub b) (r k))
    (fun k ↦ order_expPull_ne_top (h.order_ne_top b) (h.radius_pos k)) h.characteristic_pos
    (fun R ↦ by
      rcases lt_or_ge R 0 with hR | hR
      · refine ⟨0, Eventually.of_forall fun k ↦ ?_⟩
        simp [closedBall_eq_empty.2 hR]
      · obtain ⟨C, -, hC⟩ := h.exists_eventually_setIntegral_abs_log_le b hR
        exact ⟨C, h𝓤 hC⟩)
    (fun R ↦ by
      obtain ⟨C, -, hC⟩ := h.exists_eventually_sum_abs_divisor_le b (abs_nonneg R)
      simp only [suppBall_abs] at hC
      exact ⟨C, h𝓤 hC⟩)
  exact ⟨v, hv, fun k ↦ locallyIntegrable_normLog (meromorphic_expPull (h.meromorphic_sub b) (r k))
    (order_expPull_ne_top (h.order_ne_top b) (h.radius_pos k)) _, hvi, hvt⟩

section limits

variable (h : IsExtremalSequence F ρ r) {𝓤 : Ultrafilter ℕ} (h𝓤 : (𝓤 : Filter ℕ) ≤ atTop)
  {v : ℂ → ℝ} (hv : TendstoLocL1 (𝓤 : Filter ℕ) (heightSeq F r) v)
  {u : ℂ → ℂ → ℝ} (hu : ∀ b, TendstoLocL1 (𝓤 : Filter ℕ) (coordSeq F r b) (u b))

include h h𝓤

theorem tendsto_inv_characteristic : Tendsto (fun k ↦ (characteristic F ⊤ (r k))⁻¹)
    (𝓤 : Filter ℕ) (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp h.tendsto_characteristic).mono_left h𝓤

include hv in
theorem ae_height_nonneg : ∀ᵐ P, 0 ≤ v P := by
  refine hv.ae_nonneg fun R ↦ ⟨fun k P ↦ log⁺ ‖expPull (deriv F) (r k) P‖ /
    characteristic F ⊤ (r k), Eventually.of_forall fun k ↦ (h.integrableOn_posLog
      h.meromorphic.deriv h.deriv_order_ne_top k R).div_const _, ?_, ?_⟩
  · simp only [integral_div]
    exact (h.tendsto_setIntegral_posLog_deriv R).mono_left h𝓤
  · exact Eventually.of_forall fun k ↦ Eventually.of_forall fun P ↦
      ⟨div_nonneg Real.posLog_nonneg (h.characteristic_pos k).le,
        neg_posLog_le_normLog (h.characteristic_pos k) P⟩

-- The functions `log⁺ ‖F‖ + C`, divided by `T (r k)`, tend to zero.
theorem tendsto_setIntegral_posLog_add_const (C R : ℝ) :
    (∀ k, IntegrableOn (fun P ↦ (log⁺ ‖expPull F (r k) P‖ + C) / characteristic F ⊤ (r k))
      (closedBall 0 R)) ∧
    Tendsto (fun k ↦ ∫ P in closedBall (0 : ℂ) R, (log⁺ ‖expPull F (r k) P‖ + C) /
      characteristic F ⊤ (r k)) (𝓤 : Filter ℕ) (𝓝 0) := by
  have i1 (k : ℕ) := h.integrableOn_posLog h.meromorphic h.order_ne_top' k R
  have i2 : IntegrableOn (fun _ : ℂ ↦ C) (closedBall 0 R) :=
    integrableOn_const measure_closedBall_lt_top.ne
  refine ⟨fun k ↦ ((i1 k).add i2).div_const _, ?_⟩
  have h1 := ((h.tendsto_setIntegral_posLog R).mono_left h𝓤).add
    ((h.tendsto_inv_characteristic h𝓤).const_mul (volume.real (closedBall (0 : ℂ) R) * C))
  rw [mul_zero, add_zero] at h1
  refine h1.congr fun k ↦ ?_
  rw [integral_div, integral_add (i1 k) i2, setIntegral_const, smul_eq_mul]
  ring

include hu in
theorem ae_coord_nonneg (b : ℂ) : ∀ᵐ P, 0 ≤ u b P := by
  refine (hu b).ae_nonneg fun R ↦ ?_
  obtain ⟨h1, h2⟩ := h.tendsto_setIntegral_posLog_add_const h𝓤 (log⁺ ‖b‖ + Real.log 2) R
  refine ⟨_, Eventually.of_forall h1, h2, Eventually.of_forall fun k ↦
    Eventually.of_forall fun P ↦ ⟨?_, ?_⟩⟩
  · exact div_nonneg (add_nonneg Real.posLog_nonneg (add_nonneg Real.posLog_nonneg
      (Real.log_nonneg (by norm_num)))) (h.characteristic_pos k).le
  · refine le_trans (neg_le_neg ?_) (neg_posLog_le_normLog (h.characteristic_pos k) P)
    exact div_le_div_of_nonneg_right (posLog_norm_sub_le _ _) (h.characteristic_pos k).le

include hu in
theorem ae_min_coord_eq_zero {b c : ℂ} (hbc : b ≠ c) : ∀ᵐ P, min (u b P) (u c P) = 0 := by
  have h1 : ∀ᵐ P, 0 ≤ -min (u b P) (u c P) := by
    refine ((hu b).neg_min (hu c)).ae_nonneg fun R ↦ ⟨fun k _ ↦ log⁺ (2 / ‖b - c‖) *
      (characteristic F ⊤ (r k))⁻¹, Eventually.of_forall fun k ↦
        integrableOn_const measure_closedBall_lt_top.ne, ?_, ?_⟩
    · simp only [setIntegral_const, smul_eq_mul]
      have h2 := ((h.tendsto_inv_characteristic h𝓤).const_mul (log⁺ (2 / ‖b - c‖))).const_mul
        (volume.real (closedBall (0 : ℂ) R))
      simpa using h2
    · refine Eventually.of_forall fun k ↦ Eventually.of_forall fun P ↦ ?_
      have hT := h.characteristic_pos k
      refine ⟨mul_nonneg Real.posLog_nonneg (inv_nonneg.2 hT.le), neg_le_neg ?_⟩
      have h3 := min_posLog_inv_le hbc (expPull F (r k) P)
      have h4 := normLog_le_posLog (g := expPull (fun z ↦ F z - b) (r k)) hT P
      have h5 := normLog_le_posLog (g := expPull (fun z ↦ F z - c) (r k)) hT P
      refine (min_le_min h4 h5).trans ?_
      rw [min_div_div_right hT.le, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h3 (inv_nonneg.2 hT.le)
  filter_upwards [h1, h.ae_coord_nonneg h𝓤 hu b, h.ae_coord_nonneg h𝓤 hu c] with P h2 h3 h4
  exact le_antisymm (by linarith) (le_min h3 h4)

include hv hu in
theorem ae_sum_coord_le_height (A : Finset ℂ) : ∀ᵐ P, ∑ b ∈ A, u b P ≤ v P := by
  have h1 : ∀ᵐ P, 0 ≤ v P - 1 * ∑ b ∈ A, u b P := by
    refine (hv.sub_const_mul (TendstoLocL1.finset_sum A fun b _ ↦ hu b) 1).ae_nonneg fun R ↦ ?_
    obtain ⟨E, hE0, hEi, hEt, hE⟩ := h.exists_error A (abs_nonneg R)
    have hsub : closedBall (0 : ℂ) R ⊆ closedBall 0 |R| :=
      closedBall_subset_closedBall (le_abs_self R)
    have i1 (k : ℕ) := h.integrableOn_posLog h.meromorphic.deriv h.deriv_order_ne_top k R
    refine ⟨fun k P ↦ (log⁺ ‖expPull (deriv F) (r k) P‖ + E k P) / characteristic F ⊤ (r k),
      ?_, ?_, ?_⟩
    · exact h𝓤 (hEi.mono fun k hk ↦ ((i1 k).add (hk.mono_set hsub)).div_const _)
    · have h2 := ((h.tendsto_setIntegral_posLog_deriv R).add hEt).mono_left h𝓤
      rw [add_zero] at h2
      refine squeeze_zero' ?_ ?_ h2
      · exact Eventually.of_forall fun k ↦ integral_nonneg fun P ↦
          div_nonneg (add_nonneg Real.posLog_nonneg (hE0 k P)) (h.characteristic_pos k).le
      · refine h𝓤 (hEi.mono fun k hk ↦ ?_)
        rw [integral_div, integral_add (i1 k) (hk.mono_set hsub), add_div]
        refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (h.characteristic_pos k).le)
        exact setIntegral_mono_set hk (Eventually.of_forall (hE0 k)) (Eventually.of_forall hsub)
    · refine h𝓤 (hE.mono fun k hk ↦ ?_)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hk] with P hP
      have hT := h.characteristic_pos k
      refine ⟨div_nonneg (add_nonneg Real.posLog_nonneg (hE0 k P)) hT.le, ?_⟩
      have h3 : ∑ b ∈ A, coordSeq F r b k P ≤
          (log⁺ ‖expPull (deriv F) (r k) P‖⁻¹ + E k P) / characteristic F ⊤ (r k) := by
        calc ∑ b ∈ A, coordSeq F r b k P ≤ ∑ b ∈ A,
              log⁺ ‖expPull (fun z ↦ F z - b) (r k) P‖⁻¹ / characteristic F ⊤ (r k) :=
              Finset.sum_le_sum fun b _ ↦ normLog_le_posLog hT P
          _ ≤ _ := by
              rw [← Finset.sum_div]
              exact div_le_div_of_nonneg_right hP.1 hT.le
      have h4 : heightSeq F r k P = (log⁺ ‖expPull (deriv F) (r k) P‖⁻¹ -
          log⁺ ‖expPull (deriv F) (r k) P‖) / characteristic F ⊤ (r k) := by
        rw [heightSeq, normLog, ← Real.posLog_sub_posLog_inv]
        ring
      rw [one_mul, h4]
      have h5 : (log⁺ ‖expPull (deriv F) (r k) P‖⁻¹ - log⁺ ‖expPull (deriv F) (r k) P‖) /
          characteristic F ⊤ (r k) - (log⁺ ‖expPull (deriv F) (r k) P‖⁻¹ + E k P) /
            characteristic F ⊤ (r k) = -((log⁺ ‖expPull (deriv F) (r k) P‖ + E k P) /
              characteristic F ⊤ (r k)) := by ring
      linarith
  filter_upwards [h1] with P hP
  linarith

/-- The normalised integral of the characteristic function over a bounded range of `log r`. -/
noncomputable def charInt (F : ℂ → ℂ) (r : ℕ → ℝ) (a b : ℝ) (k : ℕ) : ℝ :=
  2 * π * (∫ s in a..b, characteristic F ⊤ (r k * exp s)) / characteristic F ⊤ (r k)

theorem exists_tendsto_charInt {a b : ℝ} (hab : a ≤ b) :
    ∃ L, Tendsto (charInt F r a b) (𝓤 : Filter ℕ) (𝓝 L) := by
  obtain ⟨C, hC0, hC⟩ := h.eventually_integral_characteristic_le hab
  refine exists_tendsto_of_eventually_abs_le 𝓤 (C := 2 * π * C) (h𝓤 ?_)
  filter_upwards [hC, h.eventually_one_le_radius (-a)] with k hk hr
  have hT := h.characteristic_pos k
  have h1 : 0 ≤ ∫ s in a..b, characteristic F ⊤ (r k * exp s) :=
    intervalIntegral.integral_nonneg hab fun s hs ↦
      characteristic_nonneg (hr.2 s (by simpa using hs.1))
  rw [charInt, abs_of_nonneg (by positivity), div_le_iff₀ hT]
  have h2 := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 2 * π)
  linarith

-- An upper bound for the limits of the normalised integrals of the characteristic function.
theorem limit_charInt_le {s L : ℝ}
    (hL : Tendsto (charInt F r (s - 1) (s + 1)) (𝓤 : Filter ℕ) (𝓝 L)) :
    L ≤ 8 * π * exp |ρ| * exp (ρ * s) := by
  have hab : s - 1 ≤ s + 1 := by linarith
  refine le_of_tendsto hL (h𝓤 ?_)
  filter_upwards [h.growth (|s| + 1), h.eventually_one_le_radius 0] with k hk hr
  have hT := h.characteristic_pos k
  have h1 := intervalIntegral.integral_mono_on hab (h.intervalIntegrable_characteristic hr.1 hab)
    (continuous_const.intervalIntegrable _ _)
    (g := fun _ ↦ 2 * (exp |ρ| * exp (ρ * s)) * characteristic F ⊤ (r k)) fun t ht ↦ by
      have h2 : |t - s| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h3 : |t| ≤ |s| + 1 := by
        have := abs_sub_abs_le_abs_sub t s
        linarith
      refine (hk t h3).trans ?_
      rw [← Real.exp_add]
      gcongr
      have h4 : ρ * (t - s) ≤ |ρ| := by
        calc ρ * (t - s) ≤ |ρ * (t - s)| := le_abs_self _
          _ = |ρ| * |t - s| := abs_mul _ _
          _ ≤ |ρ| * 1 := by gcongr
          _ = |ρ| := mul_one _
      linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [charInt, div_le_iff₀ hT]
  calc _ ≤ 2 * π * ((s + 1 - (s - 1)) *
        (2 * (exp |ρ| * exp (ρ * s)) * characteristic F ⊤ (r k))) := by gcongr
    _ = _ := by ring

-- A lower bound for the limits of the normalised integrals of the characteristic function.
theorem le_limit_charInt {a b L : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hL : Tendsto (charInt F r a b) (𝓤 : Filter ℕ) (𝓝 L)) : 2 * π * (b - a) ≤ L := by
  refine ge_of_tendsto hL (h𝓤 ?_)
  filter_upwards [h.eventually_one_le_radius 0] with k hr
  have hT := h.characteristic_pos k
  have h1 := intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable _ _)
    (h.intervalIntegrable_characteristic hr.1 hab)
    (f := fun _ ↦ characteristic F ⊤ (r k)) fun t ht ↦ by
      refine characteristic_monotoneOn h.meromorphic hr.1 (mul_pos hr.1 (exp_pos t)) ?_
      exact le_mul_of_one_le_right hr.1.le (Real.one_le_exp (ha.trans ht.1))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [charInt, le_div_iff₀ hT, mul_assoc]
  gcongr

include hv in
-- The integrals of the height over boxes are at most twice those of the characteristic.
theorem setIntegral_box_height_le {a b L : ℝ} (hab : a ≤ b)
    (hL : Tendsto (charInt F r a b) (𝓤 : Filter ℕ) (𝓝 L)) : ∫ P in box a b, v P ≤ 2 * L := by
  have hsub := IsGrowthSequence.box_subset_closedBall_max a b
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1 := hv.tendsto_setIntegral hsub
  have h2 := (hL.const_mul 2).add_const ε
  refine le_of_tendsto_of_tendsto h1 h2 (h𝓤 ?_)
  filter_upwards [h.eventually_integral_proximity_deriv_le hab
    (ε := ε / (2 * π)) (by positivity), h.eventually_one_le_radius (-a)] with k hk hr
  have hT := h.characteristic_pos k
  have h3 : 0 ≤ ∫ s in a..b, (ramDivisor F).logCounting (r k * exp s) :=
    intervalIntegral.integral_nonneg hab fun s hs ↦
      logCounting_ramDivisor_nonneg h.meromorphic h.order_ne_top (hr.2 s (by simpa using hs.1))
  have h4 : 0 ≤ ∫ s in a..b, proximity F ⊤ (r k * exp s) :=
    intervalIntegral.integral_nonneg hab fun s _ ↦ proximity_nonneg _
  have i1 := integrableOn_box_posLog_norm_inv_expPull h.meromorphic.deriv h.deriv_order_ne_top hr.1
    a b
  have h5 : ∫ P in box a b, heightSeq F r k P ≤
      ∫ P in box a b, log⁺ ‖expPull (deriv F) (r k) P‖⁻¹ / characteristic F ⊤ (r k) :=
    integral_mono ((integrableOn_closedBall (hv.integrable k) 0 _).mono_set hsub) (i1.div_const _)
      fun P ↦ normLog_le_posLog hT P
  rw [integral_div, (setIntegral_box_posLog_norm_inv h.meromorphic.deriv h.deriv_order_ne_top hr.1
    hab).2] at h5
  refine h5.trans ?_
  rw [charInt, div_le_iff₀ hT]
  have h6 : ∫ s in a..b, proximity (deriv F) 0 (r k * exp s) ≤
      2 * (∫ s in a..b, characteristic F ⊤ (r k * exp s)) +
        ε / (2 * π) * characteristic F ⊤ (r k) := by linarith
  calc _ ≤ 2 * π * (2 * (∫ s in a..b, characteristic F ⊤ (r k * exp s)) +
        ε / (2 * π) * characteristic F ⊤ (r k)) := by gcongr
    _ = _ := by field_simp

include hu in
-- The integrals of the coordinates over boxes are bounded below in terms of deficiencies.
theorem le_setIntegral_box_coord {a b L : ℝ} (hab : a ≤ b)
    (hL : Tendsto (charInt F r a b) (𝓤 : Filter ℕ) (𝓝 L)) {c : ℂ} {d : ℝ}
    (hd : ∀ ε > 0, ∀ᶠ R in atTop, (d - ε) * characteristic F ⊤ R ≤ proximity F (c : WithTop ℂ) R) :
    d * L ≤ ∫ P in box a b, u c P := by
  have hsub := IsGrowthSequence.box_subset_closedBall_max a b
  have h1 := (hu c).tendsto_setIntegral hsub
  have hε : ∀ ε > 0, (d - ε) * L ≤ ∫ P in box a b, u c P := by
    intro ε hε
    obtain ⟨j1, j2⟩ := h.tendsto_setIntegral_posLog_add_const h𝓤 (log⁺ ‖c‖ + Real.log 2)
      (max |a| |b| + 2 * π)
    have h2 := (hL.const_mul (d - ε)).sub j2
    rw [sub_zero] at h2
    refine le_of_tendsto_of_tendsto h2 h1 (h𝓤 ?_)
    filter_upwards [h.eventually_forall_radius (hd ε hε) a, h.eventually_one_le_radius (-a)]
      with k hk hr
    have hT := h.characteristic_pos k
    have hFc := h.meromorphic_sub c
    have i1 := integrableOn_box_posLog_norm_inv_expPull hFc (h.order_ne_top c) hr.1 a b
    have i2 := integrableOn_box_posLog_norm_expPull hFc (h.order_ne_top c) hr.1 a b
    have h3 : ∫ P in box a b, coordSeq F r c k P =
        (∫ P in box a b, log⁺ ‖expPull (fun z ↦ F z - c) (r k) P‖⁻¹) / characteristic F ⊤ (r k) -
          (∫ P in box a b, log⁺ ‖expPull (fun z ↦ F z - c) (r k) P‖) /
            characteristic F ⊤ (r k) := by
      rw [← integral_div, ← integral_div, ← integral_sub (i1.div_const _) (i2.div_const _)]
      refine integral_congr_ae (Eventually.of_forall fun P ↦ ?_)
      simp only [coordSeq, normLog]
      rw [← Real.posLog_sub_posLog_inv]
      ring
    have h4 : (∫ P in box a b, log⁺ ‖expPull (fun z ↦ F z - c) (r k) P‖) /
        characteristic F ⊤ (r k) ≤ ∫ P in closedBall (0 : ℂ) (max |a| |b| + 2 * π),
          (log⁺ ‖expPull F (r k) P‖ + (log⁺ ‖c‖ + Real.log 2)) / characteristic F ⊤ (r k) := by
      rw [← integral_div]
      refine (integral_mono (i2.div_const _) ((j1 k).mono_set hsub) fun P ↦ ?_).trans
        (setIntegral_mono_set (j1 k) (Eventually.of_forall fun P ↦ ?_) (Eventually.of_forall hsub))
      · exact div_le_div_of_nonneg_right (posLog_norm_sub_le _ _) hT.le
      · exact div_nonneg (add_nonneg Real.posLog_nonneg (add_nonneg Real.posLog_nonneg
          (Real.log_nonneg (by norm_num)))) hT.le
    rw [h3, (setIntegral_box_posLog_norm_inv hFc (h.order_ne_top c) hr.1 hab).2]
    refine sub_le_sub ?_ h4
    have i3 := (setIntegral_box_posLog_norm_inv hFc (h.order_ne_top c) hr.1 hab).1
    have h5 := intervalIntegral.integral_mono_on hab
      ((h.intervalIntegrable_characteristic hr.1 hab).const_mul (d - ε)) i3 fun s hs ↦ by
        have := hk s hs.1
        rwa [IsGrowthSequence.proximity_coe_eq] at this
    rw [intervalIntegral.integral_const_mul] at h5
    rw [charInt, mul_div_assoc', div_le_div_iff_of_pos_right hT]
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith
  -- let `ε` tend to zero
  have h2 : Tendsto (fun ε : ℝ ↦ (d - ε) * L) (𝓝[>] 0) (𝓝 ((d - 0) * L)) :=
    (((continuous_const.sub continuous_id).mul continuous_const).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [sub_zero] at h2
  exact le_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun ε hε' ↦ hε ε hε')

end limits

end IsExtremalSequence

end ValueDistribution
