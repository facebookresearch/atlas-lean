/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.AreaSecondMain
public import MathlibExt.Analysis.Complex.ValueDistribution.LogNormLimit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Meromorphic functions with extremal deficiency sum

If the finite values of a meromorphic function have deficiency sum two, then along a sequence of
radii of controlled growth the ramification divisor and the proximity function to `∞` are negligible
compared to the characteristic. The integrals of `|log ‖F'‖|` and the numbers of zeros and poles of
`F'` on bounded sets, in the exponential coordinate, are bounded by multiples of `T (r k)`.
-/

public section

open MeasureTheory Metric Real Set Filter Topology MeromorphicOn

namespace ValueDistribution

/-- A sequence of positive radii `r k` of controlled growth for a non-constant meromorphic function
`F`, with characteristic `T (r k) > 0` for all `k`. For every `ε > 0` there is a finite set `A` of
complex numbers such that for all sufficiently large `R` the sum of the proximities of `F` to the
points of `A` at radius `R` is at least `(2 - ε) * T R`. -/
structure IsExtremalSequence (F : ℂ → ℂ) (ρ : ℝ) (r : ℕ → ℝ) : Prop
    extends IsGrowthSequence F ρ r where
  radius_pos : ∀ k, 0 < r k
  characteristic_pos : ∀ k, 0 < characteristic F ⊤ (r k)
  deficiency_sum : ∀ ε > 0, ∃ A : Finset ℂ, ∀ᶠ R in atTop,
    (2 - ε) * characteristic F ⊤ R ≤ ∑ c ∈ A, proximity F (c : WithTop ℂ) R

theorem tendsto_div_zero_of_eventually {f T : ℕ → ℝ} (hT : ∀ k, 0 < T k)
    (h0 : ∀ᶠ k in atTop, 0 ≤ f k) (h : ∀ ε > 0, ∀ᶠ k in atTop, f k ≤ ε * T k) :
    Tendsto (fun k ↦ f k / T k) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h0, h (ε / 2) (half_pos hε)] with k h1 h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg h1 (hT k).le), div_lt_iff₀ (hT k)]
  nlinarith [hT k]

theorem suppBall_abs (D : Function.locallyFinsupp ℂ ℤ) (R : ℝ) : suppBall D |R| = suppBall D R := by
  ext u
  rw [mem_suppBall (abs_nonneg R), suppBall, Set.Finite.mem_toFinset, Function.mem_support]
  by_cases hu : u ∈ closedBall (0 : ℂ) |R|
  · rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _ hu]
    rw [mem_closedBall_zero_iff] at hu
    simp [hu]
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
    rw [mem_closedBall_zero_iff] at hu
    simp [hu]

namespace IsGrowthSequence

variable {F : ℂ → ℂ} {ρ : ℝ} {r : ℕ → ℝ}

theorem eventually_integral_characteristic_le (h : IsGrowthSequence F ρ r) {a b : ℝ}
    (hab : a ≤ b) : ∃ C, 0 ≤ C ∧ ∀ᶠ k in atTop,
      ∫ s in a..b, characteristic F ⊤ (r k * exp s) ≤ C * characteristic F ⊤ (r k) := by
  set S := max |a| |b| with hS
  refine ⟨(b - a) * (2 * exp (|ρ| * S)), mul_nonneg (sub_nonneg.2 hab) (by positivity), ?_⟩
  filter_upwards [h.eventually_characteristic_le S, h.eventually_one_le_radius 0] with k hk hr
  have h1 := intervalIntegral.integral_mono_on hab (h.intervalIntegrable_characteristic hr.1 hab)
    (continuous_const.intervalIntegrable _ _) (g := fun _ ↦ 2 * exp (|ρ| * S) *
      characteristic F ⊤ (r k)) fun s hs ↦ hk s (abs_le_max_abs_abs hs.1 hs.2)
  refine h1.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

-- Radii `r k * exp s`, `s ≥ a`, are eventually in any neighbourhood of infinity.
theorem eventually_forall_radius (h : IsGrowthSequence F ρ r) {p : ℝ → Prop}
    (hp : ∀ᶠ R in atTop, p R) (a : ℝ) : ∀ᶠ k in atTop, ∀ s, a ≤ s → p (r k * exp s) := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hp
  filter_upwards [h.tendsto_radius.eventually_ge_atTop (|R₀| * exp (-a))] with k hk s hs
  refine hR₀ _ ((le_abs_self R₀).trans ?_)
  calc |R₀| = |R₀| * exp (-a) * exp a := by rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ r k * exp s := by gcongr; exact (by positivity : 0 ≤ |R₀| * exp (-a)).trans hk

end IsGrowthSequence

namespace IsExtremalSequence

variable {F : ℂ → ℂ} {ρ : ℝ} {r : ℕ → ℝ}

-- The ramification and the proximity to `∞` are negligible.
theorem eventually_integral_ramification_le (h : IsExtremalSequence F ρ r) {a b : ℝ}
    (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop,
      (∫ s in a..b, (ramDivisor F).logCounting (r k * exp s)) +
        ∫ s in a..b, proximity F ⊤ (r k * exp s) ≤ ε * characteristic F ⊤ (r k) := by
  obtain ⟨C, hC0, hC⟩ := h.eventually_integral_characteristic_le hab
  obtain ⟨A, hA⟩ := h.deficiency_sum (ε / (2 * (C + 1))) (by positivity)
  filter_upwards [hC, h.eventually_second_main A hab (half_pos hε),
    h.eventually_forall_radius hA a, h.eventually_one_le_radius 0,
    h.eventually_one_le_characteristic] with k h1 h2 h3 hr hT
  set T := characteristic F ⊤ (r k) with hTdef
  have i1 (c : ℂ) : IntervalIntegrable (fun s ↦ proximity F (c : WithTop ℂ) (r k * exp s))
      volume a b := by
    rw [IsGrowthSequence.proximity_coe_eq]
    exact (setIntegral_box_posLog_norm_inv (h.meromorphic_sub c) (h.order_ne_top c) hr.1 hab).1
  have h4 : (2 - ε / (2 * (C + 1))) * ∫ s in a..b, characteristic F ⊤ (r k * exp s) ≤
      ∑ c ∈ A, ∫ s in a..b, proximity F (c : WithTop ℂ) (r k * exp s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_finsetSum fun c _ ↦ i1 c]
    refine intervalIntegral.integral_mono_on hab
      ((h.intervalIntegrable_characteristic hr.1 hab).const_mul _) ?_ fun s hs ↦ h3 s hs.1
    refine (IntervalIntegrable.sum A fun c _ ↦ i1 c).congr fun s _ ↦ ?_
    simp only [Finset.sum_apply]
  have h5 : ε / (2 * (C + 1)) * ∫ s in a..b, characteristic F ⊤ (r k * exp s) ≤ ε / 2 * T := by
    calc _ ≤ ε / (2 * (C + 1)) * (C * T) := by gcongr
      _ = ε / 2 * T * (C / (C + 1)) := by field_simp
      _ ≤ ε / 2 * T * 1 := by
        gcongr
        exact div_le_one_of_le₀ (by linarith) (by linarith)
      _ = _ := mul_one _
  linarith

theorem tendsto_logCounting_ramDivisor (h : IsExtremalSequence F ρ r) (R : ℝ) :
    Tendsto (fun k ↦ (ramDivisor F).logCounting (r k * exp R) / characteristic F ⊤ (r k)) atTop
      (𝓝 0) := by
  have hR : R ≤ R + 1 := by linarith
  refine tendsto_div_zero_of_eventually h.characteristic_pos ?_ fun ε hε ↦ ?_
  · filter_upwards [h.eventually_one_le_radius (-R)] with k hk
    exact logCounting_ramDivisor_nonneg h.meromorphic h.order_ne_top (hk.2 R (by linarith))
  · filter_upwards [h.eventually_integral_ramification_le hR hε] with k hk
    have hm := logCounting_ramDivisor_mono h.meromorphic h.order_ne_top
    have h1 : (ramDivisor F).logCounting (r k * exp R) ≤
        ∫ s in R..R + 1, (ramDivisor F).logCounting (r k * exp s) := by
      have h2 := intervalIntegral.integral_mono_on hR
        (continuous_const.intervalIntegrable (μ := volume) R (R + 1))
        (IsGrowthSequence.intervalIntegrable_comp_mul_exp hm (h.radius_pos k) R (R + 1))
        (f := fun _ ↦ (ramDivisor F).logCounting (r k * exp R)) fun s hs ↦ by
          refine hm (mul_pos (h.radius_pos k) (exp_pos _)) (mul_pos (h.radius_pos k) (exp_pos _)) ?_
          have := h.radius_pos k
          have := hs.1
          gcongr
      rw [intervalIntegral.integral_const] at h2
      simpa using h2
    have h3 : 0 ≤ ∫ s in R..R + 1, proximity F ⊤ (r k * exp s) :=
      intervalIntegral.integral_nonneg hR fun s _ ↦ proximity_nonneg _
    linarith

-- If the positive part of the divisor of `g` is bounded by the ramification divisor, the zeros of
-- `g` are negligible in the exponential coordinate.
theorem tendsto_sum_max_divisor (h : IsExtremalSequence F ρ r) {g : ℂ → ℂ} (hg : Meromorphic g)
    (hgF : ∀ z, max 0 (divisor g univ z) ≤ ramDivisor F z) (R : ℝ) :
    Tendsto (fun k ↦ (∑ u ∈ suppBall (divisor (expPull g (r k)) univ) R,
      max 0 (divisor (expPull g (r k)) univ u : ℝ)) / characteristic F ⊤ (r k)) atTop (𝓝 0) := by
  have h1 := (h.tendsto_logCounting_ramDivisor (|R| + 1)).const_mul (stripCount |R|)
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun k ↦ div_nonneg
    (Finset.sum_nonneg fun u _ ↦ le_max_left _ _) (h.characteristic_pos k).le) ?_ h1
  filter_upwards [h.eventually_one_le_radius 0] with k hk
  rw [← suppBall_abs, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (h.characteristic_pos k).le
  refine le_trans (Finset.sum_le_sum fun u _ ↦ ?_) (sum_expPull_le_logCounting
    (ramDivisor_nonneg h.meromorphic h.order_ne_top) (h.radius_pos k)
    (hk.2 |R| (by simp)) fun u hu ↦ ((mem_suppBall (abs_nonneg R)).1 hu).1)
  rw [divisor_expPull hg (h.radius_pos k)]
  have h2 := hgF (r k * Complex.exp u)
  exact_mod_cast h2

-- The proximity of `F` to `∞` is negligible in the exponential coordinate.
theorem tendsto_setIntegral_posLog (h : IsExtremalSequence F ρ r) (R : ℝ) :
    Tendsto (fun k ↦ (∫ P in closedBall (0 : ℂ) R, log⁺ ‖expPull F (r k) P‖) /
      characteristic F ⊤ (r k)) atTop (𝓝 0) := by
  have hF0 : ∀ z, meromorphicOrderAt F z ≠ ⊤ := by simpa using h.order_ne_top 0
  rcases lt_or_ge R 0 with hR | hR
  · simp [closedBall_eq_empty.2 hR]
  have hRR : -R ≤ R := by linarith
  refine tendsto_div_zero_of_eventually h.characteristic_pos (Eventually.of_forall fun k ↦
    integral_nonneg fun P ↦ Real.posLog_nonneg) fun ε hε ↦ ?_
  have hc := stripCount_nonneg R
  filter_upwards [h.eventually_integral_ramification_le hRR
    (ε := ε / ((stripCount R + 1) * (2 * π))) (by positivity), h.eventually_one_le_radius R]
    with k hk hr
  set T := characteristic F ⊤ (r k) with hTdef
  have hT := h.characteristic_pos k
  have h1 := setIntegral_closedBall_le_of_periodic (f := fun P ↦ log⁺ ‖expPull F (r k) P‖)
    (R := R) (fun P ↦ Real.posLog_nonneg) (fun P n ↦ by simp only [expPull_add_two_pi_mul_I])
    (integrableOn_box_posLog_norm_expPull h.meromorphic hF0 hr.1 (-R) R)
  rw [(setIntegral_box_posLog_norm h.meromorphic hF0 hr.1 hRR).2] at h1
  have h2 : 0 ≤ ∫ s in -R..R, (ramDivisor F).logCounting (r k * exp s) :=
    intervalIntegral.integral_nonneg hRR fun s hs ↦
      logCounting_ramDivisor_nonneg h.meromorphic h.order_ne_top (hr.2 s hs.1)
  have h3 : ∫ s in -R..R, proximity F ⊤ (r k * exp s) ≤
      ε / ((stripCount R + 1) * (2 * π)) * T := by linarith
  refine h1.trans ?_
  calc _ ≤ stripCount R * (2 * π * (ε / ((stripCount R + 1) * (2 * π)) * T)) := by gcongr
    _ = ε * T * (stripCount R / (stripCount R + 1)) := by
      field_simp
    _ ≤ ε * T * 1 := by
      have : 0 ≤ ε * T := by positivity
      gcongr
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    _ = ε * T := mul_one _

-- The integral of `|log ‖F'‖|` over a disc in the exponential coordinate is `O (T (r k))`.
theorem exists_eventually_setIntegral_abs_log_deriv_le (h : IsExtremalSequence F ρ r) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ k in atTop, ∫ P in closedBall (0 : ℂ) R,
      |Real.log ‖expPull (deriv F) (r k) P‖| ≤ C * characteristic F ⊤ (r k) := by
  have hF' := h.meromorphic.deriv
  have hF'o := meromorphicOrderAt_deriv_ne_top h.meromorphic h.order_ne_top
  have hF0 : ∀ z, meromorphicOrderAt F z ≠ ⊤ := by simpa using h.order_ne_top 0
  rcases lt_or_ge R 0 with hR | hR
  · refine ⟨0, le_rfl, Eventually.of_forall fun k ↦ ?_⟩
    simp [closedBall_eq_empty.2 hR]
  have hRR : -R ≤ R := by linarith
  have hc := stripCount_nonneg R
  obtain ⟨C, hC0, hC⟩ := h.eventually_integral_characteristic_le hRR
  refine ⟨stripCount R * (2 * π * (3 * C + 2)), by positivity, ?_⟩
  filter_upwards [hC, h.eventually_integral_proximity_deriv_le hRR one_pos,
    h.eventually_sum_integral_proximity_le ∅ hRR one_pos, h.eventually_one_le_radius R]
    with k h1 h2 h3 hr
  set T := characteristic F ⊤ (r k) with hTdef
  have hT := h.characteristic_pos k
  have h4 := setIntegral_closedBall_abs_log_norm_expPull_le hF' hF'o hr.1 hR
  obtain ⟨i1, -⟩ := setIntegral_box_posLog_norm hF' hF'o hr.1 hRR
  obtain ⟨i2, -⟩ := setIntegral_box_posLog_norm_inv hF' hF'o hr.1 hRR
  obtain ⟨i3, -⟩ := setIntegral_box_posLog_norm h.meromorphic hF0 hr.1 hRR
  rw [intervalIntegral.integral_add i1 i2] at h4
  have h5 : 0 ≤ ∫ s in -R..R, (ramDivisor F).logCounting (r k * exp s) :=
    intervalIntegral.integral_nonneg hRR fun s hs ↦
      logCounting_ramDivisor_nonneg h.meromorphic h.order_ne_top (hr.2 s hs.1)
  have h6 : 0 ≤ ∫ s in -R..R, proximity F ⊤ (r k * exp s) :=
    intervalIntegral.integral_nonneg hRR fun s _ ↦ proximity_nonneg _
  have h7 : ∫ s in -R..R, proximity F ⊤ (r k * exp s) ≤
      ∫ s in -R..R, characteristic F ⊤ (r k * exp s) := by
    refine intervalIntegral.integral_mono_on hRR i3 (h.intervalIntegrable_characteristic hr.1 hRR)
      fun s hs ↦ ?_
    rw [characteristic, Pi.add_apply]
    linarith [logCounting_nonneg (f := F) (e := ⊤) (hr.2 s hs.1)]
  refine h4.trans ?_
  rw [mul_assoc (stripCount R), mul_assoc (2 * π)]
  gcongr
  linarith [h3.2]

-- The number of zeros and poles of `F'` in a disc in the exponential coordinate is `O (T (r k))`.
theorem exists_eventually_sum_abs_divisor_deriv_le (h : IsExtremalSequence F ρ r) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ k in atTop, ∑ u ∈ suppBall (divisor (expPull (deriv F) (r k)) univ) R,
      |(divisor (expPull (deriv F) (r k)) univ u : ℝ)| ≤ C * characteristic F ⊤ (r k) := by
  have hF' := h.meromorphic.deriv
  have hc := stripCount_nonneg |R|
  refine ⟨stripCount |R| * (1 + 2 * (2 * exp (|ρ| * (|R| + 1)))), by positivity, ?_⟩
  filter_upwards [h.eventually_one_le_radius 0, h.eventually_characteristic_le (|R| + 1),
    (h.tendsto_logCounting_ramDivisor (|R| + 1)).eventually_le_const one_pos] with k hr hg hN
  set T := characteristic F ⊤ (r k) with hTdef
  have hT := h.characteristic_pos k
  rw [div_le_iff₀ hT, one_mul] at hN
  rw [← suppBall_abs]
  have hS : ∀ u ∈ suppBall (divisor (expPull (deriv F) (r k)) univ) |R|, ‖u‖ ≤ |R| :=
    fun u hu ↦ ((mem_suppBall (abs_nonneg R)).1 hu).1
  have hexpR : 1 ≤ r k * exp |R| := hr.2 _ (by simp)
  have h2 := sum_expPull_le_logCounting (ramDivisor_nonneg h.meromorphic h.order_ne_top) hr.1
    hexpR hS
  have h3 := sum_expPull_le_logCounting (negPart_nonneg (divisor F univ)) hr.1 hexpR hS
  have h4 : ∀ z, |(divisor (deriv F) univ z : ℝ)| ≤
      (ramDivisor F z : ℝ) + 2 * ((divisor F univ)⁻ z : ℤ) := by
    intro z
    have h5 : |divisor (deriv F) univ z| ≤ ramDivisor F z + 2 * (divisor F univ)⁻ z := by
      have h6 := ramDivisor_nonneg h.meromorphic h.order_ne_top z
      change 0 ≤ ramDivisor F z at h6
      have h7 := negPart_nonneg (divisor F univ z)
      have h8 : divisor (deriv F) univ z = ramDivisor F z - 2 * (divisor F univ z)⁻ := by
        rw [ramDivisor_apply]
        ring
      rw [Function.locallyFinsuppWithin.negPart_apply, h8, abs_le]
      constructor <;> omega
    exact_mod_cast h5
  have h5 : (divisor F univ)⁻.logCounting (r k * exp (|R| + 1)) ≤
      2 * exp (|ρ| * (|R| + 1)) * T := by
    have h6 := hg (|R| + 1) (by rw [abs_of_nonneg (by positivity)])
    rw [characteristic, Pi.add_apply, logCounting_top] at h6
    have h7 : 0 ≤ proximity F ⊤ (r k * exp (|R| + 1)) := proximity_nonneg _
    linarith
  calc _ ≤ ∑ u ∈ suppBall (divisor (expPull (deriv F) (r k)) univ) |R|,
        ((ramDivisor F (r k * Complex.exp u) : ℝ) +
          2 * ((divisor F univ)⁻ (r k * Complex.exp u) : ℤ)) := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [divisor_expPull hF' hr.1]
        exact h4 _
    _ ≤ stripCount |R| * T + 2 * (stripCount |R| * (2 * exp (|ρ| * (|R| + 1)) * T)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have h6 := h2.trans (mul_le_mul_of_nonneg_left hN hc)
        have h7 := h3.trans (mul_le_mul_of_nonneg_left h5 hc)
        linarith
    _ = _ := by ring

-- The functions `log⁺ ‖F'‖` are negligible in the exponential coordinate.
theorem tendsto_setIntegral_posLog_deriv (h : IsExtremalSequence F ρ r) (R : ℝ) :
    Tendsto (fun k ↦ (∫ P in closedBall (0 : ℂ) R, log⁺ ‖expPull (deriv F) (r k) P‖) /
      characteristic F ⊤ (r k)) atTop (𝓝 0) := by
  have hF' := h.meromorphic.deriv
  have hF'o := meromorphicOrderAt_deriv_ne_top h.meromorphic h.order_ne_top
  have hF0 : ∀ z, meromorphicOrderAt F z ≠ ⊤ := by simpa using h.order_ne_top 0
  rcases lt_or_ge R 0 with hR | hR
  · simp [closedBall_eq_empty.2 hR]
  obtain ⟨E, hE0, hEi, hEt, hE⟩ := h.exists_error ∅ hR
  have h1 := (h.tendsto_setIntegral_posLog R).add hEt
  rw [add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun k ↦ div_nonneg
    (integral_nonneg fun P ↦ Real.posLog_nonneg) (h.characteristic_pos k).le) ?_ h1
  filter_upwards [hEi, hE, h.eventually_one_le_radius 0] with k hi hk hr
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (h.characteristic_pos k).le
  have i1 {G : ℂ → ℂ} (hG : Meromorphic G) (hGo : ∀ z, meromorphicOrderAt G z ≠ ⊤) :
      IntegrableOn (fun P ↦ log⁺ ‖expPull G (r k) P‖) (closedBall 0 R) := by
    refine Integrable.mono' (integrableOn_log_norm (meromorphic_expPull hG (r k))
      (order_expPull_ne_top hGo hr.1) R).abs
      (measurable_posLog_norm (meromorphic_expPull hG (r k))).aestronglyMeasurable
      (Eventually.of_forall fun P ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg, Real.abs_log_eq_posLog_add_posLog_inv]
    linarith [Real.posLog_nonneg (x := ‖expPull G (r k) P‖⁻¹)]
  rw [← integral_add (i1 h.meromorphic hF0) hi]
  exact integral_mono_ae (i1 hF' hF'o) ((i1 h.meromorphic hF0).add hi) (hk.mono fun P hP ↦ hP.2)

end IsExtremalSequence

end ValueDistribution
