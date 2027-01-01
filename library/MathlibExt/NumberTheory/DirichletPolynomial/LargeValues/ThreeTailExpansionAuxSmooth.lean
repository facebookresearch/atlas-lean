/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.StatementsAnalytic
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.ThreeTailExpansionAuxCancel
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Thin neighbourhoods of curves and the smoothed exponential sum

This file proves the step of the expansion of $S_3$ in [Guth and Maynard, *New large value estimates
for Dirichlet polynomials* (Proposition 7.2)][guth2024largevalues] that passes from the double
integrals of the cancellation within the integrals $I_m$ to the integrals $\tilde I_m$ of the
smoothed exponential sum
$\tilde R(u) = \bigl(\int B\, \beta(B(u - v)/H)\, \psi(v)\, |R_W(v)|^2 \, dv\bigr)^{1/2}$.

For $m_2 \ne 0$ the condition $|m_1 v_1 + m_2 v_2 + m_3| \le \delta$ confines $v_2$ to the
window of radius $\delta/|m_2|$ around $c = -(m_1 v_1 + m_3)/m_2$. By Cauchy–Schwarz in $v_2$,
after the substitution $v_2 \mapsto v_1 v_2$ in the first factor,
$$\int_{|v_2 - c| \le \rho} |R_W(v_2/v_1)|\, |R_W(v_2)| \, dv_2 \le
\frac{\sqrt 2}{B}\, \tilde R(c/v_1)\, \tilde R(c)$$
as soon as $2\rho \le H/B$, because the bumps $\beta$ and $\psi$ majorize the window and the
range $v_2 \in [1/4, 4]$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory

/-! ### The bumps -/

private theorem symBump_nonneg (x : ℝ) : 0 ≤ symBump x := Real.smoothTransition.nonneg _

private theorem symBump_le_one (x : ℝ) : symBump x ≤ 1 := Real.smoothTransition.le_one _

private theorem symBump_eq_one {x : ℝ} (hx : |x| ≤ 1) : symBump x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem continuous_symBump : Continuous symBump :=
  Real.smoothTransition.continuous.comp (continuous_const.sub continuous_abs)

private theorem radialBump_nonneg (v : ℝ) : 0 ≤ radialBump (1 / 4) 4 v :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem radialBump_le_one (v : ℝ) : radialBump (1 / 4) 4 v ≤ 1 :=
  (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

private theorem radialBump_eq_one {v : ℝ} (hv : v ∈ Set.Icc (1 / 4 : ℝ) 4) :
    radialBump (1 / 4) 4 v = 1 := by
  obtain ⟨h1, h2⟩ := hv
  unfold radialBump
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
  · linarith
  · rw [show 2 * v / (1 / 4) - 1 = 8 * v - 1 by ring]
    linarith

private theorem radialBump_eq_zero {v : ℝ} (hv : v ∉ Set.Icc (1 / 8 : ℝ) 8) :
    radialBump (1 / 4) 4 v = 0 := by
  unfold radialBump
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
  rcases hv with hv | hv
  · have h8 : 2 * v / (1 / 4) - 1 ≤ 0 := by
      rw [show 2 * v / (1 / 4) - 1 = 8 * v - 1 by ring]
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h8, zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 - v / 4) (by linarith), mul_zero]

private theorem continuous_radialBump : Continuous (radialBump (1 / 4) 4) := by
  unfold radialBump
  have := Real.smoothTransition.continuous
  fun_prop

/-! ### The smoothed exponential sum -/

-- The integrand defining `R̃(u)²`.
private def smInt (W : Finset ℝ) (H B u v : ℝ) : ℝ :=
  B * symBump (B * (u - v) / H) * radialBump (1 / 4) 4 v * ‖expSum W v‖ ^ 2

private theorem smInt_nonneg (W : Finset ℝ) {H B : ℝ} (hB : 0 ≤ B) (u v : ℝ) :
    0 ≤ smInt W H B u v := by
  unfold smInt
  have := symBump_nonneg (B * (u - v) / H)
  have := radialBump_nonneg v
  positivity

private theorem measurable_smInt (W : Finset ℝ) (H B u : ℝ) : Measurable (smInt W H B u) := by
  have := measurable_expSum W
  have := continuous_symBump.measurable
  have := continuous_radialBump.measurable
  unfold smInt
  fun_prop

private theorem norm_smInt_le (W : Finset ℝ) {H B : ℝ} (hB : 0 ≤ B) (u v : ℝ) :
    ‖smInt W H B u v‖ ≤ (Set.Icc (1 / 8 : ℝ) 8).indicator (fun _ => B * (W.card : ℝ) ^ 2) v := by
  rw [Real.norm_eq_abs, abs_of_nonneg (smInt_nonneg W hB u v)]
  by_cases hv : v ∈ Set.Icc (1 / 8 : ℝ) 8
  · rw [Set.indicator_of_mem hv]
    unfold smInt
    have h1 := symBump_le_one (B * (u - v) / H)
    have h2 := radialBump_le_one v
    have h3 := norm_expSum_le_card W v
    have h4 := symBump_nonneg (B * (u - v) / H)
    have h5 := radialBump_nonneg v
    calc B * symBump (B * (u - v) / H) * radialBump (1 / 4) 4 v * ‖expSum W v‖ ^ 2
        ≤ B * 1 * 1 * (W.card : ℝ) ^ 2 := by gcongr
      _ = B * (W.card : ℝ) ^ 2 := by ring
  · rw [Set.indicator_of_notMem hv, smInt, radialBump_eq_zero hv]
    simp

private theorem integrable_indicator_Icc (C : ℝ) :
    Integrable ((Set.Icc (1 / 8 : ℝ) 8).indicator fun _ => C) :=
  (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc

private theorem integrable_smInt (W : Finset ℝ) {H B : ℝ} (hB : 0 ≤ B) (u : ℝ) :
    Integrable (smInt W H B u) :=
  Integrable.mono' (integrable_indicator_Icc _) (measurable_smInt W H B u).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => norm_smInt_le W hB u v)

private theorem smoothedExpSum_sq (W : Finset ℝ) {H B : ℝ} (hB : 0 ≤ B) (u : ℝ) :
    smoothedExpSum W H B u ^ 2 = ∫ v, smInt W H B u v :=
  Real.sq_sqrt (integral_nonneg fun v => smInt_nonneg W hB u v)

private theorem smoothedExpSum_nonneg (W : Finset ℝ) (H B u : ℝ) : 0 ≤ smoothedExpSum W H B u :=
  Real.sqrt_nonneg _

private theorem continuous_smoothedExpSum (W : Finset ℝ) {H B : ℝ} (hB : 0 ≤ B) :
    Continuous (smoothedExpSum W H B) := by
  have h : Continuous fun u => ∫ v, smInt W H B u v := by
    refine continuous_of_dominated (fun u => (measurable_smInt W H B u).aestronglyMeasurable)
      (fun u => Filter.Eventually.of_forall fun v => norm_smInt_le W hB u v)
      (integrable_indicator_Icc _) (Filter.Eventually.of_forall fun v => ?_)
    unfold smInt
    have := continuous_symBump
    fun_prop
  exact Real.continuous_sqrt.comp h

/-! ### Cauchy–Schwarz in a thin window -/

-- The integral over the window `|v₂ - c| ≤ ρ`, by Cauchy–Schwarz and the bumps.
private theorem integral_window_le (W : Finset ℝ) {H B : ℝ} (hH : 0 < H) (hB : 0 < B) {v₁ : ℝ}
    (hv₁ : v₁ ∈ Set.Icc (1 / 2 : ℝ) 2) (c : ℝ) {ρ : ℝ} (hρ : 2 * ρ ≤ H / B) :
    ∫ v₂ in (1 / 2 : ℝ)..2, (if |v₂ - c| ≤ ρ then ‖expSum W (v₂ / v₁)‖ * ‖expSum W v₂‖ else 0) ≤
      Real.sqrt 2 / B * smoothedExpSum W H B (c / v₁) * smoothedExpSum W H B c := by
  set E : Set ℝ := Set.Ioc (1 / 2 : ℝ) 2 ∩ {v | |v - c| ≤ ρ} with hE
  have hEm : MeasurableSet E :=
    measurableSet_Ioc.inter (measurableSet_le (by fun_prop) measurable_const)
  set f : ℝ → ℝ := E.indicator fun v => ‖expSum W (v / v₁)‖ with hf
  set g : ℝ → ℝ := E.indicator fun v => ‖expSum W v‖ with hg
  have hv₁0 : 0 < v₁ := by linarith [hv₁.1]
  have heq : ∫ v₂ in (1 / 2 : ℝ)..2,
      (if |v₂ - c| ≤ ρ then ‖expSum W (v₂ / v₁)‖ * ‖expSum W v₂‖ else 0) =
      ∫ v₂ in Set.Ioc (1 / 2 : ℝ) 2, f v₂ * g v₂ := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    by_cases h : |v - c| ≤ ρ
    · have hvE : v ∈ E := ⟨hv, h⟩
      simp only [hf, hg, Set.indicator_of_mem hvE, h, ite_true]
    · have hvE : v ∉ E := fun h' => h h'.2
      simp only [hf, hg, Set.indicator_of_notMem hvE, h, ite_false, mul_zero]
  rw [heq]
  have hfm : Measurable f :=
    (((measurable_expSum W).comp (measurable_id.div_const v₁)).norm).indicator hEm
  have hgm : Measurable g := ((measurable_expSum W).norm).indicator hEm
  have hf0 : ∀ v, 0 ≤ f v := fun v => Set.indicator_nonneg (fun _ _ => norm_nonneg _) v
  have hg0 : ∀ v, 0 ≤ g v := fun v => Set.indicator_nonneg (fun _ _ => norm_nonneg _) v
  have hfb : ∀ v, ‖f v‖ ≤ W.card := fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 v)]
    by_cases hv : v ∈ E
    · rw [hf, Set.indicator_of_mem hv]
      exact norm_expSum_le_card W _
    · rw [hf, Set.indicator_of_notMem hv]
      positivity
  have hgb : ∀ v, ‖g v‖ ≤ W.card := fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 v)]
    by_cases hv : v ∈ E
    · rw [hg, Set.indicator_of_mem hv]
      exact norm_expSum_le_card W _
    · rw [hg, Set.indicator_of_notMem hv]
      positivity
  have hf2 : MemLp f (ENNReal.ofReal 2) (volume.restrict (Set.Ioc (1 / 2 : ℝ) 2)) :=
    MemLp.of_bound hfm.aestronglyMeasurable _ (Filter.Eventually.of_forall hfb)
  have hg2 : MemLp g (ENNReal.ofReal 2) (volume.restrict (Set.Ioc (1 / 2 : ℝ) 2)) :=
    MemLp.of_bound hgm.aestronglyMeasurable _ (Filter.Eventually.of_forall hgb)
  have hHold := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0) hf2 hg2
  -- The two square integrals.
  have hvanf : ∀ v ∉ Set.Ioc (1 / 2 : ℝ) 2, f v ^ (2 : ℝ) = 0 := fun v hv => by
    have hvE : v ∉ E := fun h => hv h.1
    rw [hf, Set.indicator_of_notMem hvE, Real.zero_rpow two_ne_zero]
  have hvang : ∀ v ∉ Set.Ioc (1 / 2 : ℝ) 2, g v ^ (2 : ℝ) = 0 := fun v hv => by
    have hvE : v ∉ E := fun h => hv h.1
    rw [hg, Set.indicator_of_notMem hvE, Real.zero_rpow two_ne_zero]
  have hF : ∫ v in Set.Ioc (1 / 2 : ℝ) 2, f v ^ (2 : ℝ) ≤
      2 / B * smoothedExpSum W H B (c / v₁) ^ 2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hvanf]
    set h : ℝ → ℝ := E.indicator fun v => ‖expSum W (v / v₁)‖ ^ 2 with hh
    have hfh : (fun v => f v ^ (2 : ℝ)) = h := funext fun v => by
      rw [Real.rpow_two]
      by_cases hv : v ∈ E
      · rw [hf, hh, Set.indicator_of_mem hv, Set.indicator_of_mem hv]
      · rw [hf, hh, Set.indicator_of_notMem hv, Set.indicator_of_notMem hv]
        norm_num
    rw [hfh]
    have hsub : ∫ v, h v = v₁ * ∫ s, h (v₁ * s) := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hv₁0), smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hv₁0.ne', one_mul]
    have hpt : ∀ s, h (v₁ * s) ≤ 1 / B * smInt W H B (c / v₁) s := fun s => by
      by_cases hs : v₁ * s ∈ E
      · rw [hh, Set.indicator_of_mem hs, mul_div_cancel_left₀ s hv₁0.ne']
        obtain ⟨⟨hs1, hs2⟩, hs3⟩ := hs
        have hs3' : |v₁ * s - c| ≤ ρ := hs3
        have hsI : s ∈ Set.Icc (1 / 4 : ℝ) 4 := by
          constructor <;> nlinarith [hv₁.1, hv₁.2]
        have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans hs3'
        have hwin : |B * (c / v₁ - s) / H| ≤ 1 := by
          rw [abs_div, abs_of_pos hH, div_le_one hH, abs_mul, abs_of_pos hB]
          have h1 : |c / v₁ - s| = |v₁ * s - c| / v₁ := by
            rw [eq_div_iff hv₁0.ne', ← abs_of_pos hv₁0, ← abs_mul, abs_of_pos hv₁0]
            rw [← abs_neg]
            congr 1
            field_simp
            ring
          have h2 : |c / v₁ - s| ≤ 2 * ρ := by
            rw [h1, div_le_iff₀ hv₁0]
            nlinarith [hv₁.1]
          calc B * |c / v₁ - s| ≤ B * (H / B) := by gcongr; linarith
            _ = H := by field_simp
        rw [smInt, symBump_eq_one hwin, radialBump_eq_one hsI]
        field_simp
        exact le_rfl
      · rw [hh, Set.indicator_of_notMem hs]
        exact mul_nonneg (by positivity) (smInt_nonneg W hB.le _ _)
    have hmono : ∫ s, h (v₁ * s) ≤ ∫ s, 1 / B * smInt W H B (c / v₁) s :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun s =>
        Set.indicator_nonneg (fun _ _ => by positivity) _)
        ((integrable_smInt W hB.le _).const_mul _) (Filter.Eventually.of_forall hpt)
    rw [integral_const_mul, ← smoothedExpSum_sq W hB.le] at hmono
    rw [hsub]
    have hR0 : 0 ≤ 1 / B * smoothedExpSum W H B (c / v₁) ^ 2 := by positivity
    calc v₁ * ∫ s, h (v₁ * s) ≤ v₁ * (1 / B * smoothedExpSum W H B (c / v₁) ^ 2) := by
          gcongr
      _ ≤ 2 * (1 / B * smoothedExpSum W H B (c / v₁) ^ 2) := by gcongr; exact hv₁.2
      _ = 2 / B * smoothedExpSum W H B (c / v₁) ^ 2 := by ring
  have hG : ∫ v in Set.Ioc (1 / 2 : ℝ) 2, g v ^ (2 : ℝ) ≤
      1 / B * smoothedExpSum W H B c ^ 2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hvang, smoothedExpSum_sq W hB.le,
      ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => Real.rpow_nonneg (hg0 v) _)
      ((integrable_smInt W hB.le _).const_mul _) (Filter.Eventually.of_forall fun v => ?_)
    simp only
    rw [Real.rpow_two]
    by_cases hv : v ∈ E
    · rw [hg, Set.indicator_of_mem hv]
      obtain ⟨⟨hv1, hv2⟩, hv3⟩ := hv
      have hv3' : |v - c| ≤ ρ := hv3
      have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans hv3'
      have hvI : v ∈ Set.Icc (1 / 4 : ℝ) 4 := ⟨by linarith, by linarith⟩
      have hwin : |B * (c - v) / H| ≤ 1 := by
        rw [abs_div, abs_of_pos hH, div_le_one hH, abs_mul, abs_of_pos hB, abs_sub_comm]
        calc B * |v - c| ≤ B * (H / B) := by gcongr; linarith
          _ = H := by field_simp
      rw [smInt, symBump_eq_one hwin, radialBump_eq_one hvI]
      field_simp
      exact le_rfl
    · rw [hg, Set.indicator_of_notMem hv]
      norm_num
      exact mul_nonneg (by positivity) (smInt_nonneg W hB.le _ _)
  have hF0 : 0 ≤ ∫ v in Set.Ioc (1 / 2 : ℝ) 2, f v ^ (2 : ℝ) :=
    integral_nonneg fun v => Real.rpow_nonneg (hf0 v) _
  have hG0 : 0 ≤ ∫ v in Set.Ioc (1 / 2 : ℝ) 2, g v ^ (2 : ℝ) :=
    integral_nonneg fun v => Real.rpow_nonneg (hg0 v) _
  have hR1 := smoothedExpSum_nonneg W H B (c / v₁)
  have hR2 := smoothedExpSum_nonneg W H B c
  have hs : Real.sqrt (2 / B) * Real.sqrt (1 / B) = Real.sqrt 2 / B := by
    rw [← Real.sqrt_mul (by positivity), show 2 / B * (1 / B) = 2 / B ^ 2 by ring,
      Real.sqrt_div' 2 (by positivity : (0 : ℝ) ≤ B ^ 2), Real.sqrt_sq hB.le]
  calc ∫ v in Set.Ioc (1 / 2 : ℝ) 2, f v * g v
      ≤ (∫ v in Set.Ioc (1 / 2 : ℝ) 2, f v ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫ v in Set.Ioc (1 / 2 : ℝ) 2, g v ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hHold
    _ ≤ (2 / B * smoothedExpSum W H B (c / v₁) ^ 2) ^ (1 / (2 : ℝ)) *
          (1 / B * smoothedExpSum W H B c ^ 2) ^ (1 / (2 : ℝ)) := by
        gcongr
    _ = Real.sqrt 2 / B * smoothedExpSum W H B (c / v₁) * smoothedExpSum W H B c := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_sq hR1, Real.sqrt_sq hR2, ← hs]
        ring

/-! ### From the double integrals to $\tilde I_m$ -/

/-- **Double integrals over thin neighbourhoods of curves.** Let $W$ be a finite set of reals,
$H, B > 0$, $m_1, m_2, m_3$ integers with $m_2 \ne 0$, and $\delta$ real with
$2\delta/|m_2| \le H/B$. Then
$$\int_{1/2}^{2} \int_{1/2}^{2} \mathbf 1\bigl[|m_1 v_1 + m_2 v_2 + m_3| \le \delta\bigr]\,
|R_W(v_1)|\, |R_W(v_2/v_1)|\, |R_W(v_2)| \, dv_2 \, dv_1 \le
\frac{\sqrt 2}{B}\, \tilde I_{(m_1, -m_2, m_3)},$$
where $\tilde I$ is built from the smoothed exponential sum $\tilde R$ of width $H$ and
scale $B$. -/
public theorem doubleIntegral_le_smoothedTripleIntegral (W : Finset ℝ) {H B : ℝ} (hH : 0 < H)
    (hB : 0 < B) (m₁ m₂ m₃ : ℤ) (hm₂ : m₂ ≠ 0) {δ : ℝ} (hδ : 2 * (δ / |(m₂ : ℝ)|) ≤ H / B) :
    ∫ v₁ in (1 / 2 : ℝ)..2, ∫ v₂ in (1 / 2 : ℝ)..2,
        (if |(m₁ : ℝ) * v₁ + m₂ * v₂ + m₃| ≤ δ then
          ‖expSum W v₁‖ * ‖expSum W (v₂ / v₁)‖ * ‖expSum W v₂‖ else 0) ≤
      Real.sqrt 2 / B * smoothedTripleIntegral W H B m₁ (-m₂) m₃ := by
  have hm₂r : (m₂ : ℝ) ≠ 0 := by exact_mod_cast hm₂
  have habs : 0 < |(m₂ : ℝ)| := abs_pos.mpr hm₂r
  set c : ℝ → ℝ := fun v₁ => (m₁ * v₁ + m₃) / (-(m₂ : ℝ)) with hc
  -- The inner integral, for fixed `v₁`.
  have hinner : ∀ v₁ ∈ Set.Icc (1 / 2 : ℝ) 2, ∫ v₂ in (1 / 2 : ℝ)..2,
      (if |(m₁ : ℝ) * v₁ + m₂ * v₂ + m₃| ≤ δ then
        ‖expSum W v₁‖ * ‖expSum W (v₂ / v₁)‖ * ‖expSum W v₂‖ else 0) ≤
      ‖expSum W v₁‖ * (Real.sqrt 2 / B * smoothedExpSum W H B (c v₁ / v₁) *
        smoothedExpSum W H B (c v₁)) := by
    intro v₁ hv₁
    have hiff : ∀ v₂ : ℝ, |(m₁ : ℝ) * v₁ + m₂ * v₂ + m₃| ≤ δ ↔ |v₂ - c v₁| ≤ δ / |(m₂ : ℝ)| := by
      intro v₂
      rw [le_div_iff₀ habs, ← abs_mul]
      have : (v₂ - c v₁) * m₂ = m₁ * v₁ + m₂ * v₂ + m₃ := by
        simp only [hc]
        field_simp
        ring
      rw [this]
    have heq : ∫ v₂ in (1 / 2 : ℝ)..2,
        (if |(m₁ : ℝ) * v₁ + m₂ * v₂ + m₃| ≤ δ then
          ‖expSum W v₁‖ * ‖expSum W (v₂ / v₁)‖ * ‖expSum W v₂‖ else 0) =
        ‖expSum W v₁‖ * ∫ v₂ in (1 / 2 : ℝ)..2,
          (if |v₂ - c v₁| ≤ δ / |(m₂ : ℝ)| then ‖expSum W (v₂ / v₁)‖ * ‖expSum W v₂‖ else 0) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v₂ _ => ?_
      simp only [hiff v₂]
      split_ifs
      · ring
      · ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (integral_window_le W hH hB hv₁ (c v₁) hδ) (norm_nonneg _)
  -- Integrability of the bound.
  have hcont : ContinuousOn (fun v₁ => ‖expSum W v₁‖ * (Real.sqrt 2 / B *
      smoothedExpSum W H B (c v₁ / v₁) * smoothedExpSum W H B (c v₁)))
      (Set.uIcc (1 / 2 : ℝ) 2) := by
    rw [Set.uIcc_of_le (by norm_num)]
    have hpos : ∀ v ∈ Set.Icc (1 / 2 : ℝ) 2, v ≠ 0 := fun v hv => by linarith [hv.1]
    have hR : ContinuousOn (fun v => ‖expSum W v‖) (Set.Icc (1 / 2 : ℝ) 2) :=
      ((continuousOn_expSum W).mono fun v hv => by
        simp only [Set.mem_Ioi]; linarith [hv.1]).norm
    have hc' : ContinuousOn c (Set.Icc (1 / 2 : ℝ) 2) := by
      simp only [hc]
      fun_prop
    have hcv : ContinuousOn (fun v => c v / v) (Set.Icc (1 / 2 : ℝ) 2) :=
      hc'.div continuousOn_id hpos
    exact hR.mul ((continuousOn_const.mul
      ((continuous_smoothedExpSum W hB.le).comp_continuousOn hcv)).mul
      ((continuous_smoothedExpSum W hB.le).comp_continuousOn hc'))
  have hint := (hcont.intervalIntegrable (μ := volume)).1
  have hlhs0 : ∀ v₁, 0 ≤ ∫ v₂ in (1 / 2 : ℝ)..2,
      (if |(m₁ : ℝ) * v₁ + m₂ * v₂ + m₃| ≤ δ then
        ‖expSum W v₁‖ * ‖expSum W (v₂ / v₁)‖ * ‖expSum W v₂‖ else 0) := fun v₁ =>
    intervalIntegral.integral_nonneg (by norm_num) fun v₂ _ => by
      split_ifs
      · positivity
      · exact le_rfl
  calc _ ≤ ∫ v₁ in (1 / 2 : ℝ)..2, ‖expSum W v₁‖ * (Real.sqrt 2 / B *
        smoothedExpSum W H B (c v₁ / v₁) * smoothedExpSum W H B (c v₁)) := by
        rw [intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_of_le (by norm_num)]
        exact integral_mono_of_nonneg (Filter.Eventually.of_forall hlhs0) hint
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall
            fun v₁ hv₁ => hinner v₁ ⟨hv₁.1.le, hv₁.2⟩))
    _ = Real.sqrt 2 / B * smoothedTripleIntegral W H B m₁ (-m₂) m₃ := by
        rw [smoothedTripleIntegral, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v _ => ?_
        simp only [hc]
        push_cast
        rw [div_div, neg_mul]
        ring

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
