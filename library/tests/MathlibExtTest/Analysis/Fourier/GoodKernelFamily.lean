/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.GoodKernelFamily

/-!
# Tests for good kernel families on the circle

* A family of nonnegative real kernels that is periodic, integrable, normalized and concentrated
  is good: the bound on the integrals of `|K ε|` follows from the normalization.
* The constant kernel `1` is normalized but not concentrated, so it is not a good family.
* With `e = min ε (1 / 2)`, the periodic interval kernels `e⁻¹` on `[-πe, πe]` form a good
  family.
* The bound on the integrals of `|K ε|` does not follow from the other conditions: with
  `e = min ε (1 / 4)`, adding `e⁻²` on `[0, e]` and `-e⁻²` on `[-2e, -e]` to the interval kernel
  `e⁻¹` on `[-πe, πe]` keeps the kernels periodic, integrable, normalized and concentrated, but
  their integrals of `|K ε|` are unbounded.
-/

namespace MathlibExtTest.Analysis.Fourier.GoodKernelFamily

open Filter MeasureTheory Real Set Topology MathlibExt.Analysis.Fourier

/-- A family of nonnegative real kernels that is $2\pi$-periodic, integrable over $[-\pi, \pi]$,
normalized and concentrated is good: the second condition then follows from the first, with
$M = 1$. -/
example (k : ℝ → ℝ → ℝ) (hk : ∀ ε > 0, ∀ t, 0 ≤ k ε t)
    (hper : ∀ ε > 0, Function.Periodic (k ε) (2 * π))
    (hint : ∀ ε > 0, IntervalIntegrable (k ε) volume (-π) π)
    (h1 : ∀ ε > 0, (2 * π)⁻¹ * ∫ t in (-π)..π, k ε t = 1)
    (h3 : ∀ δ > 0,
      Tendsto (fun ε ↦ ∫ t in {t : ℝ | δ < |t| ∧ |t| ≤ π}, k ε t) (𝓝[>] 0) (𝓝 0)) :
    IsGoodKernelFamily fun ε t ↦ (k ε t : ℂ) := by
  have hnorm : ∀ ε > 0, (fun t ↦ ‖(k ε t : ℂ)‖) = k ε := fun ε hε ↦ funext fun t ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (hk ε hε t)]
  refine ⟨fun ε hε ↦ ⟨fun t ↦ by simp only [hper ε hε t],
      ⟨(hint ε hε).1.ofReal, (hint ε hε).2.ofReal⟩⟩, fun ε hε ↦ ?_, ⟨1, fun ε hε ↦ ?_⟩,
      fun δ hδ ↦ ?_⟩
  · rw [intervalIntegral.integral_ofReal]
    exact_mod_cast h1 ε hε
  · simp only [hnorm ε hε, h1 ε hε, le_refl]
  · refine (h3 δ hδ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [hnorm ε hε]

/-- The constant kernel $1$ satisfies the first two conditions but not the third, so it is not a
good family: on $\pi / 2 < |t| \le \pi$ its integral is $\pi$ for every $\varepsilon$. -/
example : ¬ IsGoodKernelFamily fun _ _ ↦ (1 : ℂ) := by
  rintro ⟨-, -, -, h3⟩
  have h := h3 (π / 2) (by positivity)
  simp only [norm_one, setIntegral_const, smul_eq_mul, mul_one] at h
  have h0 := tendsto_const_nhds_iff.1 h
  have hsub : Ioc (π / 2) π ⊆ {t : ℝ | π / 2 < |t| ∧ |t| ≤ π} := fun t ht ↦ by
    have hpos : 0 < t := lt_trans (by positivity) ht.1
    exact ⟨by rw [abs_of_pos hpos]; exact ht.1, by rw [abs_of_pos hpos]; exact ht.2⟩
  have hfin : volume {t : ℝ | π / 2 < |t| ∧ |t| ≤ π} ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono fun t ht ↦ abs_le.1 ht.2)
  have hle := measureReal_mono hsub hfin
  rw [Real.volume_real_Ioc, h0] at hle
  linarith [le_max_left (π - π / 2) 0, Real.pi_pos]

/-- The `2π`-periodic function that agrees with `g` on `[-π, π)`. -/
noncomputable def periodize (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  g (toIcoMod Real.two_pi_pos (-π) t)

theorem periodize_periodic (g : ℝ → ℂ) : Function.Periodic (periodize g) (2 * π) :=
  (toIcoMod_periodic Real.two_pi_pos (-π)).comp g

/-- When `g` takes the same value at `-π` and `π`, its periodization agrees with it on
`[-π, π]`. -/
theorem eqOn_periodize {g : ℝ → ℂ} (hg : g (-π) = g π) :
    EqOn (periodize g) g (uIcc (-π) π) := by
  rw [uIcc_of_le (by linarith [Real.pi_pos])]
  intro t ht
  rcases ht.2.lt_or_eq with h | h
  · rw [periodize, (toIcoMod_eq_self Real.two_pi_pos).2 ⟨ht.1, by linarith⟩]
  · subst h
    have h2 := toIcoMod_add_right Real.two_pi_pos (-π) (-π)
    rw [toIcoMod_apply_left, show -π + 2 * π = π by ring] at h2
    rw [periodize, h2, hg]

theorem intervalIntegrable_indicator_Icc {E : Type*} [NormedAddCommGroup E] (a b : ℝ) (c : E) :
    IntervalIntegrable ((Icc a b).indicator fun _ ↦ c) volume (-π) π :=
  ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator
    measurableSet_Icc).intervalIntegrable

/-- Over `[-π, π]`, the indicator of `[a, b] ⊆ (-π, π]` times `c` integrates to `(b - a) • c`. -/
theorem integral_indicator_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) (ha : -π < a) (hb : b ≤ π) (c : E) :
    ∫ t in (-π)..π, (Icc a b).indicator (fun _ ↦ c) t = (b - a) • c := by
  have hsub : Icc a b ⊆ Ioc (-π) π := fun t ht ↦ ⟨ha.trans_le ht.1, ht.2.trans hb⟩
  rw [intervalIntegral.integral_of_le (by linarith), integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_left.2 hsub, setIntegral_const,
    Real.volume_real_Icc_of_le hab]

/-- The kernel equal to `ε⁻¹` on `[-πε, πε]` and to `0` elsewhere. -/
noncomputable def box (ε : ℝ) : ℝ → ℂ :=
  (Icc (-(π * ε)) (π * ε)).indicator fun _ ↦ (ε : ℂ)⁻¹

theorem box_eq_zero {ε t : ℝ} (h : π * ε < |t|) : box ε t = 0 :=
  indicator_of_notMem (fun ht ↦ (abs_le.2 ht).not_gt h) _

theorem box_neg_pi {ε : ℝ} (h1 : ε < 1) : box ε (-π) = box ε π := by
  have hπ := Real.pi_pos
  rw [box_eq_zero (by rw [abs_neg, abs_of_pos hπ]; nlinarith),
    box_eq_zero (by rw [abs_of_pos hπ]; nlinarith)]

theorem integral_box {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∫ t in (-π)..π, box ε t = 2 * π := by
  have hπ := Real.pi_pos
  have hε : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
  rw [box, integral_indicator_Icc (by nlinarith) (by nlinarith) (by nlinarith), Complex.real_smul]
  push_cast
  field_simp
  ring

theorem integral_norm_box {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∫ t in (-π)..π, ‖box ε t‖ = 2 * π := by
  have hπ := Real.pi_pos
  have hn : (fun t ↦ ‖box ε t‖) = (Icc (-(π * ε)) (π * ε)).indicator fun _ ↦ ε⁻¹ := by
    funext t
    rw [box, norm_indicator_eq_indicator_norm, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg h0.le]
  rw [hn, integral_indicator_Icc (by nlinarith) (by nlinarith) (by nlinarith), smul_eq_mul]
  field_simp
  ring

/-- The periodic interval kernels: $\varepsilon^{-1}$ on $[-\pi\varepsilon, \pi\varepsilon]$ and
$0$ elsewhere on $[-\pi, \pi)$, extended with period $2\pi$, for $0 < \varepsilon \le 1/2$ (and the
kernel of $1/2$ for larger $\varepsilon$), form a good family. -/
example : IsGoodKernelFamily fun ε ↦ periodize (box (min ε (1 / 2))) := by
  have hπ := Real.pi_pos
  have he : ∀ ε : ℝ, 0 < ε → 0 < min ε (1 / 2) ∧ min ε (1 / 2) < 1 := fun ε hε ↦
    ⟨lt_min hε (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  refine ⟨fun ε hε ↦ ⟨periodize_periodic _, ?_⟩, fun ε hε ↦ ?_, ⟨1, fun ε hε ↦ ?_⟩,
    fun δ hδ ↦ ?_⟩ <;> beta_reduce
  · obtain ⟨h0, h1⟩ := he ε hε
    exact (intervalIntegrable_congr ((eqOn_periodize (box_neg_pi h1)).mono
      uIoc_subset_uIcc)).2 (intervalIntegrable_indicator_Icc _ _ _)
  · obtain ⟨h0, h1⟩ := he ε hε
    rw [intervalIntegral.integral_congr (eqOn_periodize (box_neg_pi h1)), integral_box h0 h1,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 hπ.ne'))]
  · obtain ⟨h0, h1⟩ := he ε hε
    rw [intervalIntegral.integral_congr (g := fun t ↦ ‖box (min ε (1 / 2)) t‖)
      fun t ht ↦ congrArg norm (eqOn_periodize (box_neg_pi h1) ht), integral_norm_box h0 h1,
      inv_mul_cancel₀ (by positivity)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (δ / π) (1 / 2) by positivity)] with ε hε
    obtain ⟨hε0, hεm⟩ := hε
    have hε2 : ε < 1 / 2 := hεm.trans_le (min_le_right _ _)
    have hεδ : π * ε < δ := by
      have := hεm.trans_le (min_le_left _ _)
      rw [lt_div_iff₀ hπ] at this
      linarith
    rw [min_eq_left hε2.le]
    refine (setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_).symm
    rw [eqOn_periodize (box_neg_pi (by linarith))
      (by rw [uIcc_of_le (by linarith)]; exact abs_le.1 ht.2), box_eq_zero (hεδ.trans ht.1),
      norm_zero]

/-- The kernel `ε⁻¹` on `[-πε, πε]`, plus `ε⁻²` on `[0, ε]`, minus `ε⁻²` on `[-2ε, -ε]`. -/
noncomputable def oscBox (ε t : ℝ) : ℂ :=
  box ε t + ((Icc 0 ε).indicator (fun _ ↦ (ε : ℂ)⁻¹ ^ 2) t -
    (Icc (-(2 * ε)) (-ε)).indicator (fun _ ↦ (ε : ℂ)⁻¹ ^ 2) t)

theorem oscBox_eq_zero {ε t : ℝ} (h0 : 0 < ε) (h : π * ε < |t|) : oscBox ε t = 0 := by
  have h3 := Real.two_le_pi
  have hne : ∀ {a b : ℝ}, -(2 * ε) ≤ a → b ≤ ε → t ∉ Icc a b := fun ha hb ht ↦ by
    have : |t| ≤ 2 * ε := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith [mul_le_mul_of_nonneg_right h3 h0.le]
  rw [oscBox, box_eq_zero h, indicator_of_notMem (hne (by linarith) le_rfl),
    indicator_of_notMem (hne le_rfl (by linarith)), sub_zero, add_zero]

theorem oscBox_neg_pi {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : oscBox ε (-π) = oscBox ε π := by
  have hπ := Real.pi_pos
  rw [oscBox_eq_zero h0 (by rw [abs_neg, abs_of_pos hπ]; nlinarith),
    oscBox_eq_zero h0 (by rw [abs_of_pos hπ]; nlinarith)]

/-- The kernels $\varepsilon^{-1}$ on $[-\pi\varepsilon, \pi\varepsilon]$ plus $\varepsilon^{-2}$ on
$[0, \varepsilon]$ minus $\varepsilon^{-2}$ on $[-2\varepsilon, -\varepsilon]$, extended with period
$2\pi$ (for $0 < \varepsilon \le 1/4$, and the kernel of $1/4$ for larger $\varepsilon$), are
periodic, integrable, normalized and concentrated, but no constant bounds their normalized
integrals of $|K_\varepsilon|$: the second condition does not follow from the others. -/
example : ∃ K : ℝ → ℝ → ℂ,
    (∀ ε > 0, Function.Periodic (K ε) (2 * π) ∧ IntervalIntegrable (K ε) volume (-π) π) ∧
    (∀ ε > 0, (2 * π : ℂ)⁻¹ * ∫ t in (-π)..π, K ε t = 1) ∧
    (∀ δ > 0, Tendsto (fun ε ↦ ∫ t in {t : ℝ | δ < |t| ∧ |t| ≤ π}, ‖K ε t‖) (𝓝[>] 0) (𝓝 0)) ∧
    ¬ ∃ M : ℝ, ∀ ε > 0, (2 * π)⁻¹ * ∫ t in (-π)..π, ‖K ε t‖ ≤ M := by
  have hπ := Real.pi_pos
  have h3 := Real.two_le_pi
  have he : ∀ ε : ℝ, 0 < ε → 0 < min ε (1 / 4) ∧ min ε (1 / 4) < 1 := fun ε hε ↦
    ⟨lt_min hε (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hint : ∀ e : ℝ, IntervalIntegrable (oscBox e) volume (-π) π := fun e ↦
    (intervalIntegrable_indicator_Icc _ _ _).add
      ((intervalIntegrable_indicator_Icc _ _ _).sub (intervalIntegrable_indicator_Icc _ _ _))
  have hint' : ∀ ε : ℝ, 0 < ε →
      IntervalIntegrable (periodize (oscBox (min ε (1 / 4)))) volume (-π) π := fun ε hε ↦
    (intervalIntegrable_congr ((eqOn_periodize (oscBox_neg_pi (he ε hε).1
      (he ε hε).2)).mono uIoc_subset_uIcc)).2 (hint _)
  refine ⟨fun ε ↦ periodize (oscBox (min ε (1 / 4))), fun ε hε ↦ ⟨periodize_periodic _,
    hint' ε hε⟩, fun ε hε ↦ ?_, fun δ hδ ↦ ?_, ?_⟩ <;> beta_reduce
  · obtain ⟨h0, h1⟩ := he ε hε
    have h14 : min ε (1 / 4) ≤ 1 / 4 := min_le_right _ _
    have hε : ((min ε (1 / 4) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
    have hbox : IntervalIntegrable (box (min ε (1 / 4))) volume (-π) π :=
      intervalIntegrable_indicator_Icc _ _ _
    have hp := intervalIntegrable_indicator_Icc 0 (min ε (1 / 4)) (((min ε (1 / 4) : ℝ) : ℂ)⁻¹ ^ 2)
    have hn := intervalIntegrable_indicator_Icc (-(2 * min ε (1 / 4))) (-min ε (1 / 4))
      (((min ε (1 / 4) : ℝ) : ℂ)⁻¹ ^ 2)
    rw [intervalIntegral.integral_congr (eqOn_periodize (oscBox_neg_pi h0 h1))]
    simp only [oscBox]
    rw [intervalIntegral.integral_add hbox (hp.sub hn), intervalIntegral.integral_sub hp hn,
      integral_box h0 h1, integral_indicator_Icc h0.le (by linarith) (by linarith),
      integral_indicator_Icc (by linarith) (by linarith) (by linarith),
      show min ε (1 / 4) - 0 = -min ε (1 / 4) - -(2 * min ε (1 / 4)) by ring, sub_self, add_zero,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 hπ.ne'))]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (δ / π) (1 / 4) by positivity)] with ε hε
    obtain ⟨hε0, hεm⟩ := hε
    have hε4 : ε < 1 / 4 := hεm.trans_le (min_le_right _ _)
    have hεδ : π * ε < δ := by
      have := hεm.trans_le (min_le_left _ _)
      rw [lt_div_iff₀ hπ] at this
      linarith
    rw [min_eq_left hε4.le]
    refine (setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_).symm
    rw [eqOn_periodize (oscBox_neg_pi hε0 (by linarith))
      (by rw [uIcc_of_le (by linarith)]; exact abs_le.1 ht.2),
      oscBox_eq_zero hε0 (hεδ.trans ht.1), norm_zero]
  · rintro ⟨M, hM⟩
    set e : ℝ := 1 / (2 * π * (|M| + 1) + 4) with he_def
    have hden : 0 < 2 * π * (|M| + 1) + 4 := by positivity
    have he0 : 0 < e := by positivity
    have he4 : e < 1 / 4 := by
      rw [he_def, div_lt_div_iff₀ hden (by norm_num)]
      nlinarith [abs_nonneg M]
    have hmin : min e (1 / 4) = e := min_eq_left he4.le
    have hinv : e⁻¹ = 2 * π * (|M| + 1) + 4 := by rw [he_def, one_div, inv_inv]
    have hval : ∀ t ∈ uIcc 0 e, ‖periodize (oscBox (min e (1 / 4))) t‖ = e⁻¹ + e⁻¹ ^ 2 := by
      intro t ht
      rw [uIcc_of_le he0.le] at ht
      rw [hmin, eqOn_periodize (oscBox_neg_pi he0 (by linarith))
        (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩),
        oscBox, box,
        indicator_of_mem (show t ∈ Icc (-(π * e)) (π * e) from
          ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩),
        indicator_of_mem ht,
        indicator_of_notMem (show t ∉ Icc (-(2 * e)) (-e) from fun h ↦ by linarith [h.2, ht.1]),
        sub_zero,
        show (e : ℂ)⁻¹ + (e : ℂ)⁻¹ ^ 2 = ((e⁻¹ + e⁻¹ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hlow : 1 + e⁻¹ ≤ ∫ t in (-π)..π, ‖periodize (oscBox (min e (1 / 4))) t‖ := by
      have hmono := intervalIntegral.integral_mono_interval (μ := volume)
        (f := fun t ↦ ‖periodize (oscBox (min e (1 / 4))) t‖) (a := 0) (b := e)
        (by linarith) he0.le (by linarith) (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hint' e he0).norm
      rw [intervalIntegral.integral_congr hval, intervalIntegral.integral_const, smul_eq_mul]
        at hmono
      have : (e - 0) * (e⁻¹ + e⁻¹ ^ 2) = 1 + e⁻¹ := by field_simp; ring
      linarith
    have hb := hM e he0
    have hpos : 0 < (2 * π)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_left hlow hpos.le
    have hcalc : (2 * π)⁻¹ * (1 + e⁻¹) = (2 * π)⁻¹ * 5 + (|M| + 1) := by
      rw [hinv]; field_simp; ring
    linarith [le_abs_self M, mul_pos hpos (show (0 : ℝ) < 5 by norm_num)]

end MathlibExtTest.Analysis.Fourier.GoodKernelFamily
