/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.ExpPullback
public import MathlibExt.Analysis.Complex.ValueDistribution.LogDerivIntegral
public import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Meromorphic functions along sequences of radii of controlled growth

Let `F` be a non-constant meromorphic function and `r k → ∞` a sequence of radii such that the
Nevanlinna characteristic satisfies `T (r k * exp s) ≤ 2 * exp (ρ * s) * T (r k)` on bounded ranges
of `s`, for large `k`. The integrals of `|log ‖F - b‖|` in the exponential coordinate, and the
numbers of zeros and poles of `F - b` there, are then at most a multiple of `T (r k)`.
-/

public section

open MeasureTheory Metric Real Set Filter Topology MeromorphicOn

namespace ValueDistribution

/-- A non-constant meromorphic function `F` with a sequence of radii `r k → ∞` along which the
characteristic function tends to infinity and grows at most like `2 * exp (ρ * s)` on bounded ranges
of `s = log (r / r k)`. -/
structure IsGrowthSequence (F : ℂ → ℂ) (ρ : ℝ) (r : ℕ → ℝ) : Prop where
  meromorphic : Meromorphic F
  order_ne_top : ∀ b z, meromorphicOrderAt (fun z ↦ F z - b) z ≠ ⊤
  tendsto_radius : Tendsto r atTop atTop
  tendsto_characteristic : Tendsto (fun k ↦ characteristic F ⊤ (r k)) atTop atTop
  growth : ∀ R : ℝ, ∀ᶠ k in atTop, ∀ s, |s| ≤ R →
    characteristic F ⊤ (r k * exp s) ≤ 2 * exp (ρ * s) * characteristic F ⊤ (r k)

section box

variable {G : ℂ → ℂ} {r a b : ℝ}

theorem order_expPull_ne_top (hord : ∀ z, meromorphicOrderAt G z ≠ ⊤) (hr : 0 < r) (P : ℂ) :
    meromorphicOrderAt (expPull G r) P ≠ ⊤ := by
  rw [meromorphicOrderAt_expPull hr]
  exact hord _

theorem integrableOn_box_log_norm_expPull (hG : Meromorphic G)
    (hord : ∀ z, meromorphicOrderAt G z ≠ ⊤) (hr : 0 < r) (a b : ℝ) :
    IntegrableOn (fun P ↦ Real.log ‖expPull G r P‖) (box a b) := by
  have h1 := integrableOn_log_norm (meromorphic_expPull hG r) (order_expPull_ne_top hord hr)
    (max |a| |b| + 2 * π)
  refine h1.mono_set (box_subset_closedBall ?_ ?_)
  · linarith [neg_abs_le a, le_max_left |a| |b|]
  · linarith [le_abs_self b, le_max_right |a| |b|]

theorem measurable_posLog_norm (hG : Meromorphic G) : Measurable fun z ↦ log⁺ ‖G z‖ :=
  Real.continuous_posLog.measurable.comp hG.measurable.norm

theorem integrableOn_box_posLog_norm_expPull (hG : Meromorphic G)
    (hord : ∀ z, meromorphicOrderAt G z ≠ ⊤) (hr : 0 < r) (a b : ℝ) :
    IntegrableOn (fun P ↦ log⁺ ‖expPull G r P‖) (box a b) := by
  refine Integrable.mono' (integrableOn_box_log_norm_expPull hG hord hr a b).abs
    (measurable_posLog_norm (meromorphic_expPull hG r)).aestronglyMeasurable
    (Eventually.of_forall fun P ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg, Real.abs_log_eq_posLog_add_posLog_inv]
  linarith [Real.posLog_nonneg (x := ‖expPull G r P‖⁻¹)]

theorem integrableOn_box_posLog_norm_inv_expPull (hG : Meromorphic G)
    (hord : ∀ z, meromorphicOrderAt G z ≠ ⊤) (hr : 0 < r) (a b : ℝ) :
    IntegrableOn (fun P ↦ log⁺ ‖expPull G r P‖⁻¹) (box a b) := by
  refine Integrable.mono' (integrableOn_box_log_norm_expPull hG hord hr a b).abs
    (Real.continuous_posLog.measurable.comp
      (meromorphic_expPull hG r).measurable.norm.inv).aestronglyMeasurable
    (Eventually.of_forall fun P ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg, Real.abs_log_eq_posLog_add_posLog_inv]
  linarith [Real.posLog_nonneg (x := ‖expPull G r P‖)]

theorem setIntegral_box_posLog_norm (hG : Meromorphic G)
    (hord : ∀ z, meromorphicOrderAt G z ≠ ⊤) (hr : 0 < r) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ proximity G ⊤ (r * exp s)) volume a b ∧
      ∫ P in box a b, log⁺ ‖expPull G r P‖ =
        2 * π * ∫ s in a..b, proximity G ⊤ (r * exp s) :=
  setIntegral_box_expPull (φ := fun z ↦ log⁺ ‖G z‖) hab
    (integrableOn_box_posLog_norm_expPull hG hord hr a b)

theorem setIntegral_box_posLog_norm_inv (hG : Meromorphic G)
    (hord : ∀ z, meromorphicOrderAt G z ≠ ⊤) (hr : 0 < r) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ proximity G 0 (r * exp s)) volume a b ∧
      ∫ P in box a b, log⁺ ‖expPull G r P‖⁻¹ =
        2 * π * ∫ s in a..b, proximity G 0 (r * exp s) := by
  simp only [proximity_zero]
  exact setIntegral_box_expPull (φ := fun z ↦ log⁺ ‖G z‖⁻¹) hab
    (integrableOn_box_posLog_norm_inv_expPull hG hord hr a b)

-- The integral of `|log ‖G‖|` over a disc in the exponential coordinate.
theorem setIntegral_closedBall_abs_log_norm_expPull_le (hG : Meromorphic G)
    (hord : ∀ z, meromorphicOrderAt G z ≠ ⊤) (hr : 0 < r) {R : ℝ} (hR : 0 ≤ R) :
    ∫ P in closedBall (0 : ℂ) R, |Real.log ‖expPull G r P‖| ≤ stripCount R * (2 * π *
      ∫ s in -R..R, (proximity G ⊤ (r * exp s) + proximity G 0 (r * exp s))) := by
  have hRR : -R ≤ R := by linarith
  have h1 := setIntegral_closedBall_le_of_periodic (f := fun P ↦ |Real.log ‖expPull G r P‖|)
    (R := R) (fun P ↦ abs_nonneg _) (fun P n ↦ by simp only [expPull_add_two_pi_mul_I])
    (integrableOn_box_log_norm_expPull hG hord hr (-R) R).abs
  refine h1.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (stripCount_nonneg R))
  obtain ⟨h2, h3⟩ := setIntegral_box_posLog_norm hG hord hr hRR
  obtain ⟨h4, h5⟩ := setIntegral_box_posLog_norm_inv hG hord hr hRR
  rw [intervalIntegral.integral_add h2 h4, mul_add, ← h3, ← h5,
    ← integral_add (integrableOn_box_posLog_norm_expPull hG hord hr _ _)
      (integrableOn_box_posLog_norm_inv_expPull hG hord hr _ _)]
  exact integral_congr_ae (Eventually.of_forall fun P ↦ Real.abs_log_eq_posLog_add_posLog_inv _)

end box

section first

variable {F : ℂ → ℂ}

-- Consequences of the first main theorem for the proximity and counting functions of `F - b`.
theorem exists_forall_proximity_add_le (hF : Meromorphic F) (b : ℂ) : ∃ C, 0 ≤ C ∧ ∀ r, 1 ≤ r →
    0 ≤ proximity (fun z ↦ F z - b) ⊤ r ∧ 0 ≤ proximity (fun z ↦ F z - b) 0 r ∧
    0 ≤ logCounting (fun z ↦ F z - b) ⊤ r ∧ 0 ≤ logCounting (fun z ↦ F z - b) 0 r ∧
    proximity (fun z ↦ F z - b) ⊤ r + logCounting (fun z ↦ F z - b) ⊤ r ≤
      characteristic F ⊤ r + C ∧
    proximity (fun z ↦ F z - b) 0 r + logCounting (fun z ↦ F z - b) 0 r ≤
      characteristic F ⊤ r + C := by
  have hFb : Meromorphic fun z ↦ F z - b := hF.sub (Meromorphic.const b)
  set C₁ := log⁺ ‖b‖ + Real.log 2 with hC₁
  set C₂ := max |Real.log ‖F 0 - b‖| |Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ F z - b) 0‖|
    with hC₂
  have hC₁0 : 0 ≤ C₁ := add_nonneg Real.posLog_nonneg (Real.log_nonneg (by norm_num))
  have hC₂0 : 0 ≤ C₂ := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨C₁ + C₂, by positivity, fun r hr ↦ ?_⟩
  have h1 := (abs_le.1 (abs_characteristic_sub_characteristic_shift_le (a₀ := b) (r := r) hF)).1
  have h2 := (abs_le.1 (characteristic_sub_characteristic_inv_le (R := r) hFb)).1
  have h3 : characteristic (fun z ↦ F z - b)⁻¹ ⊤ r =
      proximity (fun z ↦ F z - b) 0 r + logCounting (fun z ↦ F z - b) 0 r := by
    rw [characteristic, Pi.add_apply, proximity_inv, logCounting_inv]
  have h4 : characteristic (fun z ↦ F z - b) ⊤ r =
      proximity (fun z ↦ F z - b) ⊤ r + logCounting (fun z ↦ F z - b) ⊤ r := rfl
  rw [h3] at h2
  refine ⟨proximity_nonneg _, proximity_nonneg _, logCounting_nonneg hr, logCounting_nonneg hr,
    ?_, ?_⟩ <;> linarith

end first

-- **Counting estimate**: the mass of a non-negative divisor on points of the disc of radius `ρ` is
-- at most its logarithmic counting function at radius `e * ρ`.
theorem sum_le_logCounting {D : Function.locallyFinsupp ℂ ℤ} (hD : 0 ≤ D) {ρ : ℝ} (hρ : 1 ≤ ρ)
    {S : Finset ℂ} (hS : ∀ z ∈ S, ‖z‖ ≤ ρ) : ∑ z ∈ S, (D z : ℝ) ≤ D.logCounting (ρ * exp 1) := by
  classical
  have hρ0 : 0 < ρ := by linarith
  have h1 := Function.locallyFinsuppWithin.sum_toClosedBall_le_logCounting hD hρ
    (r := ρ * exp 1) (by nlinarith [Real.add_one_lt_exp (one_ne_zero)])
  rw [mul_div_cancel_left₀ _ hρ0.ne', Real.log_exp, mul_one] at h1
  refine le_trans ?_ h1
  have hDz (z : ℂ) : 0 ≤ D z := hD z
  have hin (z : ℂ) (hz : ‖z‖ ≤ ρ) : D.toClosedBall ρ z = D z := by
    refine Function.locallyFinsuppWithin.toClosedBall_eval_within _ ?_
    rwa [mem_closedBall_zero_iff, abs_of_pos hρ0]
  have hsupp : (fun z ↦ ((D.toClosedBall ρ z : ℤ) : ℝ)).support ⊆
      (suppBall D ρ ∪ S : Finset ℂ) := by
    intro z hz
    rw [Function.mem_support] at hz
    rw [Finset.mem_coe, Finset.mem_union, mem_suppBall hρ0.le]
    left
    have h2 : ‖z‖ ≤ ρ := by
      by_contra h3
      refine hz ?_
      rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem, Int.cast_zero]
      rwa [mem_closedBall_zero_iff, abs_of_pos hρ0]
    refine ⟨h2, fun h3 ↦ hz ?_⟩
    rw [hin z h2, h3, Int.cast_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  calc ∑ z ∈ S, (D z : ℝ) = ∑ z ∈ S, ((D.toClosedBall ρ z : ℤ) : ℝ) :=
        Finset.sum_congr rfl fun z hz ↦ by rw [hin z (hS z hz)]
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun z hz _ ↦ ?_
      rw [Finset.mem_union, mem_suppBall hρ0.le] at hz
      rw [hin z (hz.elim (fun h ↦ h.1) (hS z))]
      exact_mod_cast hDz z

-- The counting estimate in the exponential coordinate.
theorem sum_expPull_le_logCounting {D : Function.locallyFinsupp ℂ ℤ} (hD : 0 ≤ D) {r R : ℝ}
    (hr : 0 < r) (hR : 1 ≤ r * exp R) {S : Finset ℂ} (hS : ∀ u ∈ S, ‖u‖ ≤ R) :
    ∑ u ∈ S, (D (r * Complex.exp u) : ℝ) ≤ stripCount R * D.logCounting (r * exp (R + 1)) := by
  classical
  have h1 := sum_expPull_le (d := fun z ↦ (D z : ℝ)) (S' := S.image fun u ↦ (r : ℂ) * Complex.exp u)
    hr (fun z ↦ by exact_mod_cast hD z) hS fun u hu _ ↦ Finset.mem_image_of_mem _ hu
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (stripCount_nonneg R))
  rw [Real.exp_add, ← mul_assoc]
  refine sum_le_logCounting hD hR fun z hz ↦ ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_exp]
  gcongr
  exact (Complex.re_le_norm u).trans (hS u hu)

namespace IsGrowthSequence

variable {F : ℂ → ℂ} {ρ : ℝ} {r : ℕ → ℝ}

theorem meromorphic_sub (h : IsGrowthSequence F ρ r) (b : ℂ) : Meromorphic fun z ↦ F z - b :=
  h.meromorphic.sub (Meromorphic.const b)

theorem eventually_one_le_radius (h : IsGrowthSequence F ρ r) (R : ℝ) :
    ∀ᶠ k in atTop, 0 < r k ∧ ∀ s, -R ≤ s → 1 ≤ r k * exp s := by
  filter_upwards [h.tendsto_radius.eventually_ge_atTop (exp R)] with k hk
  have h0 : 0 < r k := (exp_pos R).trans_le hk
  refine ⟨h0, fun s hs ↦ ?_⟩
  calc (1 : ℝ) = exp R * exp (-R) := by rw [← Real.exp_add]; simp
    _ ≤ r k * exp s := by gcongr

theorem eventually_one_le_characteristic (h : IsGrowthSequence F ρ r) :
    ∀ᶠ k in atTop, 1 ≤ characteristic F ⊤ (r k) :=
  h.tendsto_characteristic.eventually_ge_atTop 1

-- A uniform form of the growth condition.
theorem eventually_characteristic_le (h : IsGrowthSequence F ρ r) (R : ℝ) :
    ∀ᶠ k in atTop, ∀ s, |s| ≤ R →
      characteristic F ⊤ (r k * exp s) ≤ 2 * exp (|ρ| * R) * characteristic F ⊤ (r k) := by
  filter_upwards [h.growth R, h.eventually_one_le_characteristic] with k hk hT s hs
  refine (hk s hs).trans ?_
  have h1 : ρ * s ≤ |ρ| * R := by
    calc ρ * s ≤ |ρ * s| := le_abs_self _
      _ = |ρ| * |s| := abs_mul _ _
      _ ≤ |ρ| * R := by gcongr
  gcongr

-- The integral of `|log ‖F - b‖|` over a disc in the exponential coordinate is `O (T (r k))`.
theorem exists_eventually_setIntegral_abs_log_le (h : IsGrowthSequence F ρ r) (b : ℂ) {R : ℝ}
    (hR : 0 ≤ R) : ∃ C, 0 ≤ C ∧ ∀ᶠ k in atTop,
      ∫ P in closedBall (0 : ℂ) R, |Real.log ‖expPull (fun z ↦ F z - b) (r k) P‖| ≤
        C * characteristic F ⊤ (r k) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_forall_proximity_add_le h.meromorphic b
  set E := 2 * exp (|ρ| * R) with hE
  have hE0 : 0 < E := by positivity
  refine ⟨stripCount R * (2 * π * (2 * R * (2 * (E + C₁)))),
    mul_nonneg (stripCount_nonneg R) (by positivity), ?_⟩
  filter_upwards [h.eventually_one_le_radius R, h.eventually_one_le_characteristic,
    h.eventually_characteristic_le R] with k hk hT hg
  set T := characteristic F ⊤ (r k) with hTdef
  have hRR : -R ≤ R := by linarith
  have h2 := setIntegral_closedBall_abs_log_norm_expPull_le (h.meromorphic_sub b)
    (h.order_ne_top b) hk.1 hR
  refine h2.trans ?_
  rw [mul_assoc (stripCount R)]
  refine mul_le_mul_of_nonneg_left ?_ (stripCount_nonneg R)
  rw [mul_assoc (2 * π)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨i1, -⟩ := setIntegral_box_posLog_norm (h.meromorphic_sub b) (h.order_ne_top b) hk.1 hRR
  obtain ⟨i2, -⟩ := setIntegral_box_posLog_norm_inv (h.meromorphic_sub b) (h.order_ne_top b)
    hk.1 hRR
  have h3 : ∀ s ∈ Icc (-R) R, proximity (fun z ↦ F z - b) ⊤ (r k * exp s) +
      proximity (fun z ↦ F z - b) 0 (r k * exp s) ≤ 2 * (E + C₁) * T := by
    intro s hs
    obtain ⟨h4, h5, h6, h7, h8, h9⟩ := h1 (r k * exp s) (hk.2 s hs.1)
    have h10 := hg s (abs_le.2 hs)
    have h11 : C₁ ≤ C₁ * T := le_mul_of_one_le_right hC₁ hT
    linarith
  have h4 := intervalIntegral.integral_mono_on hRR (i1.add i2)
    (continuous_const.intervalIntegrable _ _) h3
  refine h4.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

-- The number of zeros and poles of `F - b` in a disc in the exponential coordinate is
-- `O (T (r k))`.
theorem exists_eventually_sum_abs_divisor_le (h : IsGrowthSequence F ρ r) (b : ℂ) {R : ℝ}
    (hR : 0 ≤ R) : ∃ C, 0 ≤ C ∧ ∀ᶠ k in atTop,
      ∑ u ∈ suppBall (divisor (expPull (fun z ↦ F z - b) (r k)) univ) R,
        |(divisor (expPull (fun z ↦ F z - b) (r k)) univ u : ℝ)| ≤
          C * characteristic F ⊤ (r k) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_forall_proximity_add_le h.meromorphic b
  set E := 2 * exp (|ρ| * (R + 1)) with hE
  have hE0 : 0 < E := by positivity
  refine ⟨stripCount R * (2 * (E + C₁)), mul_nonneg (stripCount_nonneg R) (by positivity), ?_⟩
  filter_upwards [h.eventually_one_le_radius R, h.eventually_one_le_characteristic,
    h.eventually_characteristic_le (R + 1)] with k hk hT hg
  set T := characteristic F ⊤ (r k) with hTdef
  set D := divisor (fun z ↦ F z - b) univ with hD
  have hS : ∀ u ∈ suppBall (divisor (expPull (fun z ↦ F z - b) (r k)) univ) R, ‖u‖ ≤ R :=
    fun u hu ↦ ((mem_suppBall hR).1 hu).1
  have hexpR : 1 ≤ r k * exp R := hk.2 R (by linarith)
  have h2 := sum_expPull_le_logCounting (posPart_nonneg D) hk.1 hexpR hS
  have h3 := sum_expPull_le_logCounting (negPart_nonneg D) hk.1 hexpR hS
  have h4 : ∑ u ∈ suppBall (divisor (expPull (fun z ↦ F z - b) (r k)) univ) R,
      |(divisor (expPull (fun z ↦ F z - b) (r k)) univ u : ℝ)| =
      (∑ u ∈ suppBall (divisor (expPull (fun z ↦ F z - b) (r k)) univ) R,
        ((D⁺ (r k * Complex.exp u) : ℤ) : ℝ)) +
      ∑ u ∈ suppBall (divisor (expPull (fun z ↦ F z - b) (r k)) univ) R,
        ((D⁻ (r k * Complex.exp u) : ℤ) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [divisor_expPull (h.meromorphic_sub b) hk.1, Function.locallyFinsuppWithin.posPart_apply,
      Function.locallyFinsuppWithin.negPart_apply, ← Int.cast_abs, ← posPart_add_negPart]
    push_cast
    rfl
  have h5 := h1 (r k * exp (R + 1)) (hk.2 _ (by linarith))
  obtain ⟨h6, h7, h8, h9, h10, h11⟩ := h5
  have h12 := hg (R + 1) (by rw [abs_of_nonneg (by linarith)])
  have h13 : C₁ ≤ C₁ * T := le_mul_of_one_le_right hC₁ hT
  have h14 : D⁺.logCounting (r k * exp (R + 1)) =
      logCounting (fun z ↦ F z - b) 0 (r k * exp (R + 1)) := by rw [logCounting_zero]
  have h15 : D⁻.logCounting (r k * exp (R + 1)) =
      logCounting (fun z ↦ F z - b) ⊤ (r k * exp (R + 1)) := by rw [logCounting_top]
  rw [h14] at h2
  rw [h15] at h3
  rw [h4]
  have h16 : logCounting (fun z ↦ F z - b) 0 (r k * exp (R + 1)) +
      logCounting (fun z ↦ F z - b) ⊤ (r k * exp (R + 1)) ≤ 2 * (E + C₁) * T := by linarith
  calc _ ≤ stripCount R * (logCounting (fun z ↦ F z - b) 0 (r k * exp (R + 1)) +
        logCounting (fun z ↦ F z - b) ⊤ (r k * exp (R + 1))) := by
        rw [mul_add]
        exact add_le_add h2 h3
    _ ≤ stripCount R * (2 * (E + C₁) * T) :=
        mul_le_mul_of_nonneg_left h16 (stripCount_nonneg R)
    _ = _ := by ring

-- The integral of `log⁺` of the logarithmic derivative of `F - b` in the exponential coordinate is
-- `o (T (r k))`.
theorem tendsto_setIntegral_posLog_logDeriv (h : IsGrowthSequence F ρ r) (b : ℂ) {S : ℝ}
    (hS : 0 ≤ S) : Tendsto (fun k ↦ (∫ P in closedBall (0 : ℂ) S,
      log⁺ ‖logDeriv (expPull (fun z ↦ F z - b) (r k)) P‖) / characteristic F ⊤ (r k))
        atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_setIntegral_posLog_norm_logDeriv_le hS
  obtain ⟨C₁, hC₁, h1⟩ := h.exists_eventually_setIntegral_abs_log_le b (R := S + 2) (by linarith)
  obtain ⟨C₂, hC₂, h2⟩ := h.exists_eventually_sum_abs_divisor_le b (R := S + 2) (by linarith)
  set K := 1 + (C₁ + C₂) with hK
  have hK1 : 1 ≤ K := by linarith
  have hlim : Tendsto (fun k ↦ C * ((1 + Real.log K) * (characteristic F ⊤ (r k))⁻¹ +
      Real.log (characteristic F ⊤ (r k)) / characteristic F ⊤ (r k))) atTop (𝓝 0) := by
    have h3 := h.tendsto_characteristic
    have h4 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      simpa using this
    have h5 := (((tendsto_inv_atTop_zero.comp h3).const_mul (1 + Real.log K)).add
      (h4.comp h3)).const_mul C
    simpa using h5
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [h.eventually_one_le_characteristic] with k hT
    exact div_nonneg (integral_nonneg fun P ↦ Real.posLog_nonneg) (by linarith)
  · filter_upwards [h1, h2, h.eventually_one_le_characteristic,
      h.eventually_one_le_radius 0] with k hk1 hk2 hT hk
    set T := characteristic F ⊤ (r k) with hTdef
    have hT0 : 0 < T := by linarith
    have h3 := (hC _ (meromorphic_expPull (h.meromorphic_sub b) (r k))
      (order_expPull_ne_top (h.order_ne_top b) hk.1)).2
    have h4 : Real.log (1 + (∫ z in closedBall (0 : ℂ) (S + 2),
        |Real.log ‖expPull (fun z ↦ F z - b) (r k) z‖|) +
        ∑ u ∈ suppBall (divisor (expPull (fun z ↦ F z - b) (r k)) univ) (S + 2),
          |(divisor (expPull (fun z ↦ F z - b) (r k)) univ u : ℝ)|) ≤ Real.log K + Real.log T := by
      rw [← Real.log_mul (by linarith) hT0.ne']
      have h5 : 0 ≤ ∫ z in closedBall (0 : ℂ) (S + 2),
          |Real.log ‖expPull (fun z ↦ F z - b) (r k) z‖| := integral_nonneg fun z ↦ abs_nonneg _
      have h6 : 0 ≤ ∑ u ∈ suppBall (divisor (expPull (fun z ↦ F z - b) (r k)) univ) (S + 2),
          |(divisor (expPull (fun z ↦ F z - b) (r k)) univ u : ℝ)| :=
        Finset.sum_nonneg fun u _ ↦ abs_nonneg _
      refine Real.log_le_log (by linarith) ?_
      rw [hK]
      nlinarith
    rw [div_le_iff₀ hT0]
    refine h3.trans ?_
    calc _ ≤ C * (1 + (Real.log K + Real.log T)) := by gcongr
      _ = _ := by field_simp; ring

end IsGrowthSequence

end ValueDistribution
