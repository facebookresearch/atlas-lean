/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.GrowthSequence
public import MathlibExt.Analysis.Complex.ValueDistribution.Ramification
public import Mathlib.Analysis.Complex.ValueDistribution.SecondMainTheorem

import Mathlib.Tactic.Linarith

/-!
# An area form of the second main theorem with ramification

Along a sequence of radii of controlled growth, the integrals over bounded ranges of
`s = log (r / r k)` of `∑ b ∈ A, m (r, b) + N_ram (r) + m (r, ∞)` are at most those of `2 T (r)`, up
to `o (T (r k))`.
-/

public section

open MeasureTheory Metric Real Set Filter Topology MeromorphicOn

namespace ValueDistribution

theorem ae_ne_zero_of_meromorphic {g : ℂ → ℂ} (hg : Meromorphic g)
    (hord : ∀ z, meromorphicOrderAt g z ≠ ⊤) : ∀ᵐ c : ℂ, g c ≠ 0 := by
  have hg' : MeromorphicOn g univ := hg.meromorphicOn
  have h3 := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℂ)) MeasurableSet.univ
    (hg'.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hord z)
  rwa [Measure.restrict_univ] at h3

-- The logarithmic derivative in the exponential coordinate bounds the one in the original
-- coordinate, outside the unit disc.
theorem norm_deriv_div_sub_le {F : ℂ → ℂ} (b : ℂ) {r : ℝ} (hr : 0 < r) {P : ℂ}
    (hP : 1 ≤ r * exp P.re) : ‖deriv F (r * Complex.exp P) / (F (r * Complex.exp P) - b)‖ ≤
      ‖logDeriv (expPull (fun z ↦ F z - b) r) P‖ := by
  by_cases hd : DifferentiableAt ℂ F (r * Complex.exp P)
  · have h1 : HasDerivAt (fun P ↦ (r : ℂ) * Complex.exp P) (r * Complex.exp P) P :=
      (Complex.hasDerivAt_exp P).const_mul _
    have h2 : HasDerivAt (fun P ↦ F (r * Complex.exp P) - b)
        (deriv F (r * Complex.exp P) * (r * Complex.exp P)) P :=
      (hd.hasDerivAt.comp P h1).sub_const b
    have h3 : logDeriv (expPull (fun z ↦ F z - b) r) P =
        (r * Complex.exp P) * (deriv F (r * Complex.exp P) / (F (r * Complex.exp P) - b)) := by
      rw [logDeriv_apply]
      have h4 : deriv (expPull (fun z ↦ F z - b) r) P =
          deriv F (r * Complex.exp P) * (r * Complex.exp P) := h2.deriv
      rw [h4, expPull]
      ring
    rw [h3, norm_mul]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_exp]
  · rw [deriv_zero_of_not_differentiableAt hd, zero_div, norm_zero]
    exact norm_nonneg _

-- Closeness of `F` to the points of a finite set is bounded by smallness of `F'`, up to logarithmic
-- derivatives.
theorem exists_sum_posLog_inv_le (F : ℂ → ℂ) (A : Finset ℂ) : ∃ C, 0 ≤ C ∧ ∀ z, deriv F z ≠ 0 →
    ∑ b ∈ A, log⁺ ‖F z - b‖⁻¹ ≤
      log⁺ ‖deriv F z‖⁻¹ + ∑ b ∈ A, log⁺ ‖deriv F z / (F z - b)‖ + C := by
  obtain ⟨C, hC⟩ := exists_sum_posLog_inv_norm_sub_le A
  refine ⟨max C 0 + Real.log A.card, add_nonneg (le_max_right _ _) (Real.log_natCast_nonneg _),
    fun z hz ↦ ?_⟩
  have h1 := hC (F z)
  have h2 : ∑ b ∈ A, (F z - b)⁻¹ = (deriv F z)⁻¹ * ∑ b ∈ A, deriv F z / (F z - b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
  have h3 : log⁺ ‖∑ b ∈ A, (F z - b)⁻¹‖ ≤ log⁺ ‖deriv F z‖⁻¹ +
      (Real.log A.card + ∑ b ∈ A, log⁺ ‖deriv F z / (F z - b)‖) := by
    rw [h2, norm_mul, norm_inv]
    exact Real.posLog_mul.trans (add_le_add le_rfl (Real.posLog_norm_sum_le _ _))
  linarith [le_max_left C 0]

namespace IsGrowthSequence

variable {F : ℂ → ℂ} {ρ : ℝ} {r : ℕ → ℝ}

/-- The error function: `C` plus the sum over `b ∈ A` of the positive logarithms of the norms of
the logarithmic derivatives of `F - b` in the exponential coordinate. -/
noncomputable def errorTerm (F : ℂ → ℂ) (r : ℕ → ℝ) (A : Finset ℂ) (C : ℝ) (k : ℕ) (P : ℂ) : ℝ :=
  C + ∑ b ∈ A, log⁺ ‖logDeriv (expPull (fun z ↦ F z - b) (r k)) P‖

-- **Pointwise estimates up to a small error.** For a finite set `A` and a disc of radius `S` in the
-- exponential coordinate there are error functions `E k ≥ 0` with integrals `o (T (r k))` such
-- that, for large `k` and almost everywhere on the disc,
-- `∑ b ∈ A, log⁺ ‖1 / (F - b)‖ ≤ log⁺ ‖1 / F'‖ + E k` and `log⁺ ‖F'‖ ≤ log⁺ ‖F‖ + E k`.
theorem exists_error (h : IsGrowthSequence F ρ r) (A : Finset ℂ) {S : ℝ} (hS : 0 ≤ S) :
    ∃ E : ℕ → ℂ → ℝ, (∀ k P, 0 ≤ E k P) ∧
      (∀ᶠ k in atTop, IntegrableOn (E k) (closedBall 0 S)) ∧
      Tendsto (fun k ↦ (∫ P in closedBall (0 : ℂ) S, E k P) / characteristic F ⊤ (r k))
        atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ᵐ P ∂volume.restrict (closedBall (0 : ℂ) S),
        ∑ b ∈ A, log⁺ ‖expPull (fun z ↦ F z - b) (r k) P‖⁻¹ ≤
          log⁺ ‖expPull (deriv F) (r k) P‖⁻¹ + E k P ∧
        log⁺ ‖expPull (deriv F) (r k) P‖ ≤ log⁺ ‖expPull F (r k) P‖ + E k P := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_sum_posLog_inv_le F A
  have hint (b : ℂ) : ∀ᶠ k in atTop, IntegrableOn
      (fun P ↦ log⁺ ‖logDeriv (expPull (fun z ↦ F z - b) (r k)) P‖) (closedBall 0 S) := by
    obtain ⟨C, -, hC⟩ := exists_setIntegral_posLog_norm_logDeriv_le hS
    filter_upwards [h.eventually_one_le_radius 0] with k hk
    exact (hC _ (meromorphic_expPull (h.meromorphic_sub b) (r k))
      (order_expPull_ne_top (h.order_ne_top b) hk.1)).1
  have hint' : ∀ᶠ k in atTop, ∀ b ∈ insert 0 A, IntegrableOn
      (fun P ↦ log⁺ ‖logDeriv (expPull (fun z ↦ F z - b) (r k)) P‖) (closedBall 0 S) :=
    (eventually_all_finset _).2 fun b _ ↦ hint b
  have hsum0 (A' : Finset ℂ) (k : ℕ) (P : ℂ) :
      0 ≤ ∑ b ∈ A', log⁺ ‖logDeriv (expPull (fun z ↦ F z - b) (r k)) P‖ :=
    Finset.sum_nonneg fun b _ ↦ Real.posLog_nonneg
  refine ⟨errorTerm F r (insert 0 A) C, fun k P ↦ add_nonneg hC0 (hsum0 _ k P), ?_, ?_, ?_⟩
  · filter_upwards [hint'] with k hk
    exact (integrableOn_const measure_closedBall_lt_top.ne).add (integrable_finsetSum _ hk)
  · have h1 : Tendsto (fun k ↦ (C * volume.real (closedBall (0 : ℂ) S)) *
        (characteristic F ⊤ (r k))⁻¹ + ∑ b ∈ insert 0 A, (∫ P in closedBall (0 : ℂ) S,
          log⁺ ‖logDeriv (expPull (fun z ↦ F z - b) (r k)) P‖) / characteristic F ⊤ (r k))
        atTop (𝓝 0) := by
      have h2 := ((tendsto_inv_atTop_zero.comp h.tendsto_characteristic).const_mul
        (C * volume.real (closedBall (0 : ℂ) S))).add (tendsto_finsetSum (insert 0 A)
          fun b _ ↦ h.tendsto_setIntegral_posLog_logDeriv b hS)
      simpa using h2
    refine h1.congr' ?_
    filter_upwards [hint'] with k hk
    simp only [errorTerm]
    rw [integral_add (integrableOn_const measure_closedBall_lt_top.ne) (integrable_finsetSum _ hk),
      setIntegral_const, integral_finsetSum _ hk, add_div, Finset.sum_div, smul_eq_mul]
    ring
  · filter_upwards [h.eventually_one_le_radius S] with k hk
    have h1 := ae_ne_zero_of_meromorphic (meromorphic_expPull h.meromorphic.deriv (r k))
      (order_expPull_ne_top (meromorphicOrderAt_deriv_ne_top h.meromorphic h.order_ne_top) hk.1)
    have h2 := ae_ne_zero_of_meromorphic (meromorphic_expPull (h.meromorphic_sub 0) (r k))
      (order_expPull_ne_top (h.order_ne_top 0) hk.1)
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2,
      ae_restrict_mem measurableSet_closedBall] with P hP1 hP2 hPS
    rw [mem_closedBall_zero_iff] at hPS
    have hre : 1 ≤ r k * exp P.re :=
      hk.2 _ (by linarith [neg_abs_le P.re, Complex.abs_re_le_norm P])
    have h3 (b : ℂ) : log⁺ ‖deriv F (r k * Complex.exp P) / (F (r k * Complex.exp P) - b)‖ ≤
        log⁺ ‖logDeriv (expPull (fun z ↦ F z - b) (r k)) P‖ :=
      Real.posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _))
        (norm_deriv_div_sub_le b hk.1 hre)
    constructor
    · have h4 := hC _ hP1
      have h5 : ∑ b ∈ A, log⁺ ‖deriv F (r k * Complex.exp P) / (F (r k * Complex.exp P) - b)‖ ≤
          ∑ b ∈ insert 0 A, log⁺ ‖logDeriv (expPull (fun z ↦ F z - b) (r k)) P‖ :=
        (Finset.sum_le_sum fun b _ ↦ h3 b).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _)
            fun b _ _ ↦ Real.posLog_nonneg)
      simp only [errorTerm, expPull] at h4 h5 ⊢
      linarith
    · have h4 : log⁺ ‖deriv F (r k * Complex.exp P)‖ ≤ log⁺ ‖F (r k * Complex.exp P)‖ +
          log⁺ ‖deriv F (r k * Complex.exp P) / (F (r k * Complex.exp P) - 0)‖ := by
        have h5 : F (r k * Complex.exp P) ≠ 0 := by simpa [expPull] using hP2
        have h6 : deriv F (r k * Complex.exp P) = F (r k * Complex.exp P) *
            (deriv F (r k * Complex.exp P) / (F (r k * Complex.exp P) - 0)) := by
          rw [sub_zero, mul_div_cancel₀ _ h5]
        conv_lhs => rw [h6]
        rw [norm_mul]
        exact Real.posLog_mul
      have h5 : log⁺ ‖logDeriv (expPull (fun z ↦ F z - 0) (r k)) P‖ ≤
          ∑ b ∈ insert 0 A, log⁺ ‖logDeriv (expPull (fun z ↦ F z - b) (r k)) P‖ :=
        Finset.single_le_sum (f := fun b ↦ log⁺ ‖logDeriv (expPull (fun z ↦ F z - b) (r k)) P‖)
          (fun b _ ↦ Real.posLog_nonneg) (Finset.mem_insert_self 0 A)
      have h6 := h3 0
      simp only [errorTerm, expPull] at h4 h5 h6 ⊢
      linarith

-- Interval integrability along `s ↦ R * exp s` of functions monotone on `(0, ∞)`.
theorem intervalIntegrable_comp_mul_exp {f : ℝ → ℝ} (hf : MonotoneOn f (Ioi 0)) {R : ℝ}
    (hR : 0 < R) (a b : ℝ) : IntervalIntegrable (fun s ↦ f (R * exp s)) volume a b := by
  refine Monotone.intervalIntegrable fun s t hst ↦ hf ?_ ?_ ?_
  · exact mul_pos hR (exp_pos _)
  · exact mul_pos hR (exp_pos _)
  · gcongr

theorem box_subset_closedBall_max (a b : ℝ) :
    box a b ⊆ closedBall 0 (max |a| |b| + 2 * π) :=
  box_subset_closedBall (by linarith [neg_abs_le a, le_max_left |a| |b|])
    (by linarith [le_abs_self b, le_max_right |a| |b|])

theorem proximity_coe_eq (F : ℂ → ℂ) (c : ℂ) :
    proximity F (c : WithTop ℂ) = proximity (fun z ↦ F z - c) 0 := by
  rw [proximity_coe, proximity_zero]

theorem intervalIntegrable_characteristic (h : IsGrowthSequence F ρ r) {k : ℕ} (hk : 0 < r k)
    {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ characteristic F ⊤ (r k * exp s)) volume a b := by
  have h1 := (setIntegral_box_posLog_norm h.meromorphic (by simpa using h.order_ne_top 0) hk hab).1
  exact h1.add (intervalIntegrable_comp_mul_exp logCounting_monotoneOn hk a b)

-- **Integrated form of the pointwise estimates.**
theorem eventually_sum_integral_proximity_le (h : IsGrowthSequence F ρ r) (A : Finset ℂ) {a b : ℝ}
    (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop,
      (∑ c ∈ A, ∫ s in a..b, proximity F (c : WithTop ℂ) (r k * exp s) ≤
        (∫ s in a..b, proximity (deriv F) 0 (r k * exp s)) + ε * characteristic F ⊤ (r k)) ∧
      ∫ s in a..b, proximity (deriv F) ⊤ (r k * exp s) ≤
        (∫ s in a..b, proximity F ⊤ (r k * exp s)) + ε * characteristic F ⊤ (r k) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set S := max |a| |b| + 2 * π with hS
  have hS0 : 0 ≤ S := by positivity
  have hF' := h.meromorphic.deriv
  have hF'o := meromorphicOrderAt_deriv_ne_top h.meromorphic h.order_ne_top
  have hF0 : ∀ z, meromorphicOrderAt F z ≠ ⊤ := by simpa using h.order_ne_top 0
  have hsub := box_subset_closedBall_max a b
  obtain ⟨E, hE0, hEi, hEt, hE⟩ := h.exists_error A hS0
  filter_upwards [hEi, hE, h.eventually_one_le_radius S, h.eventually_one_le_characteristic,
    hEt.eventually_le_const (show (0 : ℝ) < ε by positivity)] with k hi hk hr hT hEk
  set T := characteristic F ⊤ (r k) with hTdef
  have hT0 : 0 < T := by linarith
  have hEb : ∫ P in box a b, E k P ≤ ε * T := by
    rw [div_le_iff₀ hT0] at hEk
    exact (setIntegral_mono_set hi (Eventually.of_forall (hE0 k)) (Eventually.of_forall hsub)).trans
      hEk
  have hEbox : IntegrableOn (E k) (box a b) := hi.mono_set hsub
  have hkb := ae_restrict_of_ae_restrict_of_subset hsub hk
  obtain ⟨-, j1⟩ := setIntegral_box_posLog_norm_inv hF' hF'o hr.1 hab
  obtain ⟨-, j2⟩ := setIntegral_box_posLog_norm hF' hF'o hr.1 hab
  obtain ⟨-, j3⟩ := setIntegral_box_posLog_norm h.meromorphic hF0 hr.1 hab
  have j4 (c : ℂ) := (setIntegral_box_posLog_norm_inv (h.meromorphic_sub c) (h.order_ne_top c)
    hr.1 hab).2
  have hπ : 1 ≤ 2 * π := by linarith [Real.two_le_pi]
  have hεT : ε * T ≤ 2 * π * (ε * T) := le_mul_of_one_le_left (by positivity) hπ
  constructor
  · have h1 : ∫ P in box a b, ∑ c ∈ A, log⁺ ‖expPull (fun z ↦ F z - c) (r k) P‖⁻¹ ≤
        ∫ P in box a b, (log⁺ ‖expPull (deriv F) (r k) P‖⁻¹ + E k P) :=
      integral_mono_ae (integrable_finsetSum _ fun c _ ↦ integrableOn_box_posLog_norm_inv_expPull
        (h.meromorphic_sub c) (h.order_ne_top c) hr.1 a b)
        ((integrableOn_box_posLog_norm_inv_expPull hF' hF'o hr.1 a b).add hEbox)
        (hkb.mono fun P hP ↦ hP.1)
    rw [integral_finsetSum _ fun c _ ↦ integrableOn_box_posLog_norm_inv_expPull
      (h.meromorphic_sub c) (h.order_ne_top c) hr.1 a b,
      integral_add (integrableOn_box_posLog_norm_inv_expPull hF' hF'o hr.1 a b) hEbox, j1] at h1
    simp only [j4] at h1
    rw [← Finset.mul_sum] at h1
    simp only [proximity_coe_eq]
    have h2 : 2 * π * ∑ c ∈ A, ∫ s in a..b, proximity (fun z ↦ F z - c) 0 (r k * exp s) ≤
        2 * π * ((∫ s in a..b, proximity (deriv F) 0 (r k * exp s)) + ε * T) := by
      rw [mul_add]
      linarith
    exact le_of_mul_le_mul_left h2 h2π
  · have h1 : ∫ P in box a b, log⁺ ‖expPull (deriv F) (r k) P‖ ≤
        ∫ P in box a b, (log⁺ ‖expPull F (r k) P‖ + E k P) :=
      integral_mono_ae (integrableOn_box_posLog_norm_expPull hF' hF'o hr.1 a b)
        ((integrableOn_box_posLog_norm_expPull h.meromorphic hF0 hr.1 a b).add hEbox)
        (hkb.mono fun P hP ↦ hP.2)
    rw [integral_add (integrableOn_box_posLog_norm_expPull h.meromorphic hF0 hr.1 a b) hEbox,
      j2, j3] at h1
    have h2 : 2 * π * ∫ s in a..b, proximity (deriv F) ⊤ (r k * exp s) ≤
        2 * π * ((∫ s in a..b, proximity F ⊤ (r k * exp s)) + ε * T) := by
      rw [mul_add]
      linarith
    exact le_of_mul_le_mul_left h2 h2π

-- **Area form of the second main theorem, first half**: a bound for the proximity function of `F'`
-- to `0`, with the ramification term.
theorem eventually_integral_proximity_deriv_le (h : IsGrowthSequence F ρ r) {a b : ℝ}
    (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop,
      (∫ s in a..b, proximity (deriv F) 0 (r k * exp s)) +
        (∫ s in a..b, (ramDivisor F).logCounting (r k * exp s)) +
          ∫ s in a..b, proximity F ⊤ (r k * exp s) ≤
        2 * (∫ s in a..b, characteristic F ⊤ (r k * exp s)) + ε * characteristic F ⊤ (r k) := by
  have hF' := h.meromorphic.deriv
  have hF'o := meromorphicOrderAt_deriv_ne_top h.meromorphic h.order_ne_top
  have hF0 : ∀ z, meromorphicOrderAt F z ≠ ⊤ := by simpa using h.order_ne_top 0
  set c := Real.log ‖meromorphicTrailingCoeffAt (deriv F) 0‖ with hc
  filter_upwards [h.eventually_sum_integral_proximity_le ∅ hab (half_pos hε),
    h.eventually_one_le_radius 0,
    h.tendsto_characteristic.eventually_ge_atTop ((b - a) * |c| / (ε / 2))] with k hk hr hT
  set T := characteristic F ⊤ (r k) with hTdef
  rw [div_le_iff₀ (half_pos hε)] at hT
  obtain ⟨i1, -⟩ := setIntegral_box_posLog_norm_inv hF' hF'o hr.1 hab
  obtain ⟨i2, -⟩ := setIntegral_box_posLog_norm hF' hF'o hr.1 hab
  obtain ⟨i3, -⟩ := setIntegral_box_posLog_norm h.meromorphic hF0 hr.1 hab
  have i4 := intervalIntegrable_comp_mul_exp
    (logCounting_ramDivisor_mono h.meromorphic h.order_ne_top) hr.1 a b
  have i5 : IntervalIntegrable (fun s ↦ logCounting F ⊤ (r k * exp s)) volume a b :=
    intervalIntegrable_comp_mul_exp logCounting_monotoneOn hr.1 a b
  have h1 : (∫ s in a..b, proximity (deriv F) 0 (r k * exp s)) +
      ∫ s in a..b, (ramDivisor F).logCounting (r k * exp s) =
      (∫ s in a..b, proximity (deriv F) ⊤ (r k * exp s)) +
        2 * (∫ s in a..b, logCounting F ⊤ (r k * exp s)) - (b - a) * c := by
    have h2 : ∀ s, proximity (deriv F) 0 (r k * exp s) +
        (ramDivisor F).logCounting (r k * exp s) = proximity (deriv F) ⊤ (r k * exp s) +
          2 * logCounting F ⊤ (r k * exp s) - c := fun s ↦
      proximity_deriv_eq h.meromorphic (mul_pos hr.1 (exp_pos s)).ne'
    rw [← intervalIntegral.integral_add i1 i4]
    simp only [h2]
    rw [intervalIntegral.integral_sub (i2.add (i5.const_mul 2)) (by simp),
      intervalIntegral.integral_add i2 (i5.const_mul 2), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
  have h2 : ∫ s in a..b, characteristic F ⊤ (r k * exp s) =
      (∫ s in a..b, proximity F ⊤ (r k * exp s)) +
        ∫ s in a..b, logCounting F ⊤ (r k * exp s) :=
    intervalIntegral.integral_add i3 i5
  have h3 : -((b - a) * c) ≤ (b - a) * |c| := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs c) (sub_nonneg.2 hab)
  rw [h1, h2]
  linarith [hk.2]

/-- **Area form of the second main theorem with ramification.** Let `r k` be a sequence of radii of
controlled growth for the non-constant meromorphic function `F` and `A` a finite set of complex
numbers. For every `ε > 0` and all large `k`, the integral over `a ≤ s ≤ b`, at the radius
`r k * exp s`, of the proximity functions of `F` to the points of `A` and to `∞` plus the
logarithmic counting function of the ramification divisor is at most the integral of twice the
characteristic function of `F` plus `ε * T (r k)`. -/
theorem eventually_second_main (h : IsGrowthSequence F ρ r) (A : Finset ℂ) {a b : ℝ}
    (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop,
      (∑ c ∈ A, ∫ s in a..b, proximity F (c : WithTop ℂ) (r k * exp s)) +
        (∫ s in a..b, (ramDivisor F).logCounting (r k * exp s)) +
          ∫ s in a..b, proximity F ⊤ (r k * exp s) ≤
        2 * (∫ s in a..b, characteristic F ⊤ (r k * exp s)) + ε * characteristic F ⊤ (r k) := by
  filter_upwards [h.eventually_sum_integral_proximity_le A hab (half_pos hε),
    h.eventually_integral_proximity_deriv_le hab (half_pos hε)] with k h1 h2
  linarith [h1.1]

end IsGrowthSequence

end ValueDistribution
