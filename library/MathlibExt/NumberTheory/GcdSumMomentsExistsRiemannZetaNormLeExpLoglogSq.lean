/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.ArithmeticFunction.GcdSumMeanPow
public import MathlibExt.NumberTheory.ArithmeticFunction.GcdSumMeanSquare
public import MathlibExt.NumberTheory.ArithmeticFunction.GcdSumMoments

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.MellinInversion
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.SumCoeff
import MathlibExt.NumberTheory.DirichletPolynomial.MeanSquare

/-!
# A bound for zeta at a well-chosen height

We estimate the mean square of zeta using a finite Dirichlet polynomial and a Mellin transform
of the fractional-part remainder. Cauchy's formula yields a simultaneous bound along a
horizontal line, as stated in `MetaMathlibExt.exists_riemannZeta_norm_le_exp_loglog_sq`.

Source: M. S. Datt, Ekta Soni, and A. Sankaranarayanan, *On the Asymptotic Formula for
the Gcd-Sum Function*, INTEGERS 26 (2026), Article A70, Lemma 7.
-/

namespace MetaMathlibExt

open Complex Filter Asymptotics MeasureTheory Set
open scoped ComplexConjugate FourierTransform SchwartzMap Topology

noncomputable section

private def zetaPartial (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)

private def fractTail (N : ℕ) : ℝ → ℂ :=
  (Ioi (N : ℝ)).indicator fun x => ((Int.fract x : ℝ) : ℂ)

private lemma fractTail_measurable (N : ℕ) : Measurable (fractTail N) :=
  (Complex.measurable_ofReal.comp measurable_fract).indicator measurableSet_Ioi

private lemma norm_fractTail_le_one (N : ℕ) (x : ℝ) : ‖fractTail N x‖ ≤ 1 := by
  by_cases hx : (N : ℝ) < x
  · rw [fractTail, indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Int.fract_nonneg x)]
    exact (Int.fract_lt_one x).le
  · simp [fractTail, hx]

private lemma mellin_fractTail_analytic {N : ℕ} (hN : 0 < N) :
    AnalyticOnNhd ℂ (fun s => mellin (fractTail N) (-s)) {s | 0 < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  have hloc : LocallyIntegrableOn (fractTail N) (Ioi 0) := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro k _ hk
    exact Measure.integrableOn_of_bounded hk.measure_lt_top.ne
      (fractTail_measurable N).aestronglyMeasurable (M := 1)
      (Eventually.of_forall (norm_fractTail_le_one N))
  have ht : fractTail N =O[atTop] fun x : ℝ => x ^ (-(0 : ℝ)) := by
    apply IsBigO.of_bound 1
    exact Eventually.of_forall fun x => by simpa using norm_fractTail_le_one N x
  have hb : fractTail N =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhdsGT (by exact_mod_cast hN : (0 : ℝ) < N)] with x hx
    exact indicator_of_notMem (not_lt_of_ge hx.2.le) _
  have h := mellin_differentiableAt_of_isBigO_rpow hloc ht
    (by simpa using hs : (-s).re < 0) (hb.trans_isBigO (isBigO_zero _ _))
    (sub_lt_self (-s).re one_pos)
  exact (h.comp s differentiableAt_id.neg).differentiableWithinAt

private lemma mellin_fractTail_eq (N : ℕ) (s : ℂ) :
    mellin (fractTail N) (-s) =
      ∫ x in Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  unfold mellin
  have heq (x : ℝ) : (x : ℂ) ^ (-s - 1) • fractTail N x =
      (Ioi (N : ℝ)).indicator
        (fun y => ((Int.fract y : ℝ) : ℂ) * (y : ℂ) ^ (-(s + 1))) x := by
    by_cases hx : (N : ℝ) < x
    · rw [fractTail, indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul, mul_comm,
        neg_add, sub_eq_add_neg]
    · rw [fractTail, indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]
  simp_rw [heq, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
    max_eq_right (Nat.cast_nonneg N)]

private lemma fract_tail_integrable (N : ℕ) (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) (Ioi (N : ℝ)) := by
  have h : (-(s + 1)).re < -1 := by simp; linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  change Integrable _ (volume.restrict (Ioi (N : ℝ)))
  refine (integrableOn_Ioi_cpow_of_lt h hN').norm.mono' ?_ ?_
  · exact ((Complex.measurable_ofReal.comp measurable_fract).mul
      (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one x).le

-- Abel summation on the terms beyond the cutoff produces the fractional-part remainder.
private lemma zeta_truncation_right {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = zetaPartial N s + (N : ℂ) ^ (1 - s) / (s - 1) -
      s * mellin (fractTail N) (-s) := by
  let a : ℕ → ℂ := fun n => if n ≤ N then 1 else 0
  let b : ℕ → ℂ := fun n => if N < n then 1 else 0
  have ha_term : ∀ n, LSeries.term a s n =
      (↑(Finset.Icc 1 N) : Set ℕ).indicator (fun k : ℕ => (k : ℂ) ^ (-s)) n := by
    intro n
    rcases n with _ | n
    · simp [LSeries.term_zero]
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero _)]
    dsimp [a]
    by_cases hn : n.succ ≤ N
    · rw [ite_eq_left hn, indicator_of_mem (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hn⟩),
        Complex.cpow_neg, one_div]
    · rw [ite_eq_right hn, indicator_of_notMem (fun h => hn (Finset.mem_Icc.mp h).2),
        zero_div]
  have ha : LSeriesSummable a s := by
    change Summable (LSeries.term a s)
    exact summable_of_ne_finset_zero (s := Finset.Icc 1 N) (fun n hn => by
      rw [ha_term, indicator_of_notMem hn])
  have has : LSeries a s = zetaPartial N s := by
    unfold LSeries zetaPartial
    simp_rw [ha_term]
    rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun n hn => indicator_of_notMem hn _)]
    exact Finset.sum_congr rfl fun n hn => indicator_of_mem hn _
  have hsum : a + b = 1 := by
    ext n
    by_cases hn : n ≤ N
    · simp [a, b, hn, not_lt_of_ge hn]
    · simp [a, b, hn, lt_of_not_ge hn]
  have hb_eq : b = 1 - a := by rw [← hsum, add_sub_cancel_left]
  have hb : LSeriesSummable b s := hb_eq ▸ LSeriesSummable.sub (LSeriesSummable_one_iff.mpr hs) ha
  have hpartial (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, b k = (↑(n - N : ℕ) : ℂ) := by
    have hf : (Finset.Icc 1 n).filter (fun k => N < k) = Finset.Ioc N n := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    simp [b, hf, Nat.card_Ioc]
  have hO : (fun n ↦ ∑ k ∈ Finset.Icc 1 n, b k) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    apply IsBigO.of_bound 1
    exact Eventually.of_forall fun n => by simp [hpartial]
  have hL := LSeries_eq_mul_integral b zero_le_one hs hb hO
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hcut : (∫ x in Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, b k) * (x : ℂ) ^ (-(s + 1))) =
        ∫ x in Ioi (N : ℝ), ((x : ℂ) - N - ((Int.fract x : ℝ) : ℂ)) *
          (x : ℂ) ^ (-(s + 1)) := by
    have hset : Ioi (1 : ℝ) ∩ Ioi (N : ℝ) = Ioi (N : ℝ) := by
      rw [Ioi_inter_Ioi, max_eq_right (by exact_mod_cast hN : (1 : ℝ) ≤ N)]
    rw [← hset, ← setIntegral_indicator measurableSet_Ioi]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [hpartial]
    by_cases hNx : (N : ℝ) < x
    · have hn : N ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith [hx.out])).mpr hNx.le
      rw [indicator_of_mem hNx, Nat.cast_sub hn, ← ofReal_natCast,
        natCast_floor_eq_intCast_floor (by linarith [hx.out]), ← Int.self_sub_fract,
        ofReal_sub]
      ring
    · have hn : ⌊x⌋₊ ≤ N := Nat.floor_le_of_le (not_lt.mp hNx)
      simp [indicator_of_notMem (show x ∉ Ioi (N : ℝ) from hNx), Nat.sub_eq_zero_of_le hn]
  rw [hcut] at hL
  have hsep (x : ℝ) (hx : x ∈ Ioi (N : ℝ)) :
      ((x : ℂ) - N - ((Int.fract x : ℝ) : ℂ)) * (x : ℂ) ^ (-(s + 1)) =
        ((x : ℂ) ^ (-s) - (N : ℂ) * (x : ℂ) ^ (-(s + 1))) -
          ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hN'.trans hx).ne'
    rw [show -s = 1 + -(s + 1) by ring, cpow_add _ _ hx0, cpow_one]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsep] at hL
  have h₁ : (-s).re < -1 := by simpa
  have h₂ : (-(s + 1)).re < -1 := by simp; linarith
  have hi₁ := integrableOn_Ioi_cpow_of_lt h₁ hN'
  have hi₂ := integrableOn_Ioi_cpow_of_lt h₂ hN'
  have hi₂' := hi₂.const_mul (N : ℂ)
  have hi₁₂ : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s) - (N : ℂ) * (x : ℂ) ^ (-(s + 1)))
      (Ioi (N : ℝ)) := hi₁.sub hi₂'
  rw [integral_sub hi₁₂ (fract_tail_integrable N hN (one_pos.trans hs)),
    integral_sub hi₁ hi₂', integral_const_mul,
    integral_Ioi_cpow_of_lt h₁ hN', integral_Ioi_cpow_of_lt h₂ hN',
    ← mellin_fractTail_eq] at hL
  simp only [ofReal_natCast, show -s + 1 = 1 - s by ring,
    show -(s + 1) + 1 = -s by ring] at hL
  have herr : (N : ℂ) ^ (1 - s) = (N : ℂ) * (N : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, cpow_add _ _ (by exact_mod_cast hN.ne'), cpow_one]
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hs)
  rw [← LSeries_one_eq_riemannZeta hs, ← hsum, LSeries_add ha hb, has, hL, herr]
  rw [show 1 - s = -(s - 1) by ring]
  field_simp
  ring

-- Remove the pole before analytically continuing the truncated formula.
private lemma zeta_truncation {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = zetaPartial N s + (N : ℂ) ^ (1 - s) / (s - 1) -
      s * mellin (fractTail N) (-s) := by
  let g : ℂ → ℂ := fun z =>
    (z - 1) * (zetaPartial N z - z * mellin (fractTail N) (-z)) + (N : ℂ) ^ (1 - z)
  let D : Set ℂ := {z | 0 < z.re}
  have hopen : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  have hpre : IsPreconnected D := (convex_halfSpace_re_gt 0).isPreconnected
  have hg : AnalyticOnNhd ℂ g D := by
    apply DifferentiableOn.analyticOnNhd _ hopen
    intro z hz
    have hm := (mellin_fractTail_analytic hN z hz).differentiableAt
    have hp : DifferentiableAt ℂ (zetaPartial N) z := by
      unfold zetaPartial
      apply DifferentiableAt.fun_sum
      intro n hn
      simp_rw [Complex.cpow_def_of_ne_zero (by
        exact_mod_cast (zero_lt_one.trans_le (Finset.mem_Icc.mp hn).1).ne' : (n : ℂ) ≠ 0)]
      fun_prop
    have hpow : DifferentiableAt ℂ (fun w : ℂ => (N : ℂ) ^ (1 - w)) z := by
      simp_rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hN.ne' : (N : ℂ) ≠ 0)]
      fun_prop
    exact (((differentiableAt_id.sub_const 1).mul
      (hp.sub (differentiableAt_id.mul hm))).add hpow).differentiableWithinAt
  have hev : riemannZeta₁ =ᶠ[𝓝 (2 : ℂ)] g := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz
    have h := riemannZeta_eq_inv_sub_mul hz1
    rw [zeta_truncation_right hN hz] at h
    dsimp [g]
    have hne := sub_ne_zero.mpr hz1
    field_simp at h ⊢
    linear_combination -h
  have ha := differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hopen
  have h := ha.eqOn_of_preconnected_of_eventuallyEq hg hpre (by norm_num [D] : (2 : ℂ) ∈ D) hev hs
  rw [riemannZeta_eq_inv_sub_mul hs1, h]
  dsimp [g]
  field_simp
  ring

-- Pair with smooth tests to relate the integral transform to the isometry on L².
private lemma classicalFourier_ae_eq {f : ℝ → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 f) =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) := by
  let F := h₂.toLp f
  have hc : Continuous (𝓕 f) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf)]
    exact BoundedContinuousFunction.continuous _
  apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable
    ((Lp.memLp (𝓕 F)).locallyIntegrable (by norm_num))
  intro g hd hg
  let φ : 𝓢(ℝ, ℂ) := (hg.comp_left (by simp : Complex.ofRealCLM 0 = 0)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hd)
  change (∫ t, φ t * (𝓕 f) t) = ∫ t, φ t * (𝓕 F) t
  calc
    _ = ∫ u, (𝓕 φ) u * f u := by
      have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
        (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ)
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        Real.continuous_fourierChar continuous_inner φ.integrable hf
      simpa using! h.symm
    _ = ∫ u, (𝓕 φ) u • F u := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with u hu
      simp [F, hu, smul_eq_mul]
    _ = _ := by
      rw [← Lp.toTemperedDistribution_apply, ← TemperedDistribution.fourier_apply,
        Lp.fourier_toTemperedDistribution_eq, Lp.toTemperedDistribution_apply]
      simp only [smul_eq_mul]

open scoped ComplexInnerProductSpace in
private lemma integral_sq_norm_fourier {f : ℝ → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    Integrable (fun t => ‖(𝓕 f) t‖ ^ 2) ∧
      (∫ t, ‖(𝓕 f) t‖ ^ 2) = ∫ t, ‖f t‖ ^ 2 := by
  let F := h₂.toLp f
  have hF := classicalFourier_ae_eq hf h₂
  have hmem : MemLp (𝓕 f) 2 := (memLp_congr_ae hF).2 (Lp.memLp (𝓕 F))
  refine ⟨(memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem, ?_⟩
  have heq (g : ℝ → ℂ) (G : Lp ℂ 2 (volume : Measure ℝ))
      (h : g =ᵐ[volume] G) :
      (↑(∫ t, ‖g t‖ ^ 2) : ℂ) = inner ℂ G G := by
    rw [← integral_complex_ofReal, L2.inner_def]
    exact integral_congr_ae (h.mono fun t ht => by simp [ht, inner_self_eq_norm_sq_to_K])
  exact Complex.ofReal_injective
    ((heq _ _ hF).trans ((Lp.inner_fourier_eq F F).trans
      (heq _ _ h₂.coeFn_toLp.symm).symm))

-- In logarithmic coordinates the remainder is a Fourier transform of an exponential tail.
private lemma integral_sq_mellin_fractTail {N : ℕ} (hN : 0 < N) {σ a b : ℝ}
    (hσ : 0 < σ) (hab : a ≤ b) :
    (∫ t in a..b, ‖mellin (fractTail N) (-((σ : ℂ) + t * I))‖ ^ 2) ≤
      2 * Real.pi * ((N : ℝ) ^ (-2 * σ) / (2 * σ)) := by
  let f : ℝ → ℂ := fun u => Real.exp (σ * u) • fractTail N (Real.exp (-u))
  have hfm : Measurable f :=
    (by fun_prop : Measurable (fun u : ℝ => Real.exp (σ * u))).smul
      ((fractTail_measurable N).comp (by fun_prop))
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let c := -Real.log N
  have hvanish : ∀ u, c < u → f u = 0 := by
    intro u hu
    have hn : Real.exp (-u) ≤ N :=
      (Real.le_log_iff_exp_le hN').mp (by dsimp [c] at hu; linarith)
    simp [f, fractTail, not_lt.mpr hn]
  have hnorm (u : ℝ) : ‖f u‖ ≤ (Iic c).indicator (fun x => Real.exp (σ * x)) u := by
    by_cases hu : u ∈ Iic c
    · rw [indicator_of_mem hu]
      dsimp [f]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_fractTail_le_one _ _)
    · rw [indicator_of_notMem hu, hvanish u (lt_of_not_ge hu), norm_zero]
  have hi : Integrable f := by
    apply ((integrableOn_exp_mul_Iic hσ c).integrable_indicator measurableSet_Iic).mono'
      hfm.aestronglyMeasurable
    exact Eventually.of_forall hnorm
  have hsquare (u : ℝ) :
      ‖f u‖ ^ 2 ≤ (Iic c).indicator (fun x => Real.exp ((2 * σ) * x)) u := by
    by_cases hu : u ∈ Iic c
    · have h := hnorm u
      rw [indicator_of_mem hu] at h ⊢
      rw [show 2 * σ * u = σ * u + σ * u by ring, Real.exp_add, ← sq]
      gcongr
    · rw [indicator_of_notMem hu, hvanish u (lt_of_not_ge hu), norm_zero, zero_pow (by decide)]
  have hdec := (integrableOn_exp_mul_Iic (mul_pos two_pos hσ) c).integrable_indicator
    measurableSet_Iic
  have hisq : Integrable (fun u => ‖f u‖ ^ 2) := hdec.mono'
    (hfm.norm.pow_const _).aestronglyMeasurable
    (Eventually.of_forall fun u => by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hsquare u)
  obtain ⟨hfouri, hfour⟩ := integral_sq_norm_fourier hi
    ((memLp_two_iff_integrable_sq_norm hfm.aestronglyMeasurable).mpr hisq)
  have hL2 : (∫ u, ‖f u‖ ^ 2) ≤ ((N : ℝ) ^ (-2 * σ) / (2 * σ)) := by
    calc
      _ ≤ ∫ u, (Iic c).indicator (fun x => Real.exp ((2 * σ) * x)) u :=
        integral_mono hisq hdec hsquare
      _ = _ := by
        rw [integral_indicator measurableSet_Iic, integral_exp_mul_Iic (mul_pos two_pos hσ),
          Real.rpow_def_of_pos hN']
        congr 2
        dsimp [c]
        ring
  have hscale : (0 : ℝ) < 2 * Real.pi := by positivity
  have hform (t : ℝ) :
      mellin (fractTail N) (-((σ : ℂ) + t * I)) = (𝓕 f) (t / -(2 * Real.pi)) := by
    rw [mellin_eq_fourier]
    simp [f, mul_re, mul_im, div_neg, neg_div]
  have hsub :
      (∫ t in b / -(2 * Real.pi)..a / -(2 * Real.pi), ‖(𝓕 f) t‖ ^ 2) ≤
        ∫ t, ‖(𝓕 f) t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le
      (by rw [div_neg, div_neg, neg_le_neg_iff]; gcongr)]
    exact setIntegral_le_integral hfouri (Eventually.of_forall fun _ => sq_nonneg _)
  simp_rw [hform]
  let g : ℝ → ℝ := fun t => ‖(𝓕 f) t‖ ^ 2
  change (∫ t in a..b, g (t / -(2 * Real.pi))) ≤ _
  rw [intervalIntegral.integral_comp_div g (neg_ne_zero.mpr hscale.ne'),
    intervalIntegral.integral_symm (b / -(2 * Real.pi)) (a / -(2 * Real.pi)),
    smul_eq_mul, neg_mul_neg]
  exact mul_le_mul_of_nonneg_left (hsub.trans (hfour.trans_le hL2)) hscale.le

private lemma zetaPartial_vertical (N : ℕ) (σ t : ℝ) :
    zetaPartial N (σ + t * I) =
      DirichletPolynomial.value N (fun n => (n : ℂ) ^ (-(σ : ℂ))) t := by
  unfold zetaPartial DirichletPolynomial.value
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : (n : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (Finset.mem_Icc.mp hn).1).ne'
  rw [neg_add, cpow_add _ _ hn0, Complex.cpow_def_of_ne_zero hn0 (-(t * I)),
    Complex.natCast_log]
  congr 2
  ring

private lemma rpow_zeta_weight {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) {σ : ℝ}
    (hσ : 1 / 2 - (4 * (1 + Real.log N))⁻¹ ≤ σ) :
    (n : ℝ) ^ (-2 * σ) ≤ Real.exp 1 * (n : ℝ)⁻¹ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hn0 := zero_lt_one.trans_le hn'
  have hlogn := Real.log_nonneg hn'
  have hlog := Real.log_le_log hn0 hnN'
  have hlogN := hlogn.trans hlog
  have hL : 0 < 4 * (1 + Real.log N) := by positivity
  have hinv : 2 * Real.log n * (4 * (1 + Real.log N))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hL]
    linarith
  have hexp : (1 - 2 * σ) * Real.log n ≤ 1 := by
    calc
      _ ≤ (2 * (4 * (1 + Real.log N))⁻¹) * Real.log n :=
        mul_le_mul_of_nonneg_right (by linarith) hlogn
      _ = 2 * Real.log n * (4 * (1 + Real.log N))⁻¹ := by ring
      _ ≤ _ := hinv
  rw [← Real.rpow_neg_one, show -2 * σ = (1 - 2 * σ) + (-1) by ring,
    Real.rpow_add hn0, Real.rpow_def_of_pos hn0 (1 - 2 * σ)]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn0.le _)
  apply Real.exp_le_exp.mpr
  rwa [mul_comm]

private lemma zeta_ne_one_of_im_pos {s : ℂ} (hs : 0 < s.im) : s ≠ 1 := by
  rintro rfl
  simp at hs

private lemma zeta_continuousOn_upper : ContinuousOn riemannZeta {s | 0 < s.im} :=
  fun _ hs =>
    (differentiableAt_riemannZeta (zeta_ne_one_of_im_pos hs)).continuousAt.continuousWithinAt

private lemma integral_zeta_vertical {U : ℝ} (hU : 4 ≤ U) {N : ℕ}
    (hUN : U ≤ N) (hNU : (N : ℝ) ≤ 2 * U) {σ : ℝ}
    (hσ : 1 / 2 - (4 * (1 + Real.log N))⁻¹ ≤ σ) (hσ' : σ ≤ 4) :
    (∫ t in U - 2..2 * U + 2, ‖riemannZeta (σ + t * I)‖ ^ 2) ≤
      (300 * (1 + Real.pi) * Real.exp 1) * U * (1 + Real.log N) ^ 2 := by
  have hN : 1 ≤ N := by exact_mod_cast (by linarith : (1 : ℝ) ≤ N)
  have hN0 : 0 < N := hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hlogN := Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N)
  let L := 1 + Real.log N
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hδ : (4 * L)⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div, div_le_iff₀ (by dsimp [L]; positivity)]
    nlinarith only [hL]
  have hσ0 : 0 < σ := by linarith
  let a := U - 2
  let b := 2 * U + 2
  have hab : a ≤ b := by dsimp [a, b]; linarith
  let s : ℝ → ℂ := fun t => σ + t * I
  have hsr (t) : (s t).re = σ := by simp [s, mul_re]
  have hsi (t) : (s t).im = t := by simp [s, mul_im]
  have htpos {t : ℝ} (ht : t ∈ Icc a b) : 0 < t := by
    have := ht.1
    dsimp [a] at this
    linarith
  have hscont : Continuous s := by unfold s; fun_prop
  have hzcont : ContinuousOn (fun t => riemannZeta (s t)) (Icc a b) :=
    zeta_continuousOn_upper.comp hscont.continuousOn (fun t ht => by simpa [hsi] using htpos ht)
  let P : ℝ → ℂ := fun t => zetaPartial N (s t)
  let F : ℝ → ℂ := fun t => mellin (fractTail N) (-(s t))
  have hFcont : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hc :=
      (mellin_fractTail_analytic hN0 (s t) (by simpa [hsr] using hσ0)).continuousAt
    exact hc.comp hscont.continuousAt
  have hPcont : Continuous P := by
    have heq : P = DirichletPolynomial.value N (fun n => (n : ℂ) ^ (-(σ : ℂ))) :=
      funext (zetaPartial_vertical N σ)
    rw [heq]
    unfold DirichletPolynomial.value
    fun_prop
  have hP : (∫ t in a..b, ‖P t‖ ^ 2) ≤ 10 * Real.exp 1 * U * L ^ 2 := by
    have hsums : (∑ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-(σ : ℂ))‖ ^ 2) ≤ Real.exp 1 * L := by
      calc
        _ ≤ ∑ n ∈ Finset.Icc 1 N, Real.exp 1 * (n : ℝ)⁻¹ := by
          apply Finset.sum_le_sum
          intro n hn
          have hn' := Finset.mem_Icc.mp hn
          rw [norm_natCast_cpow_of_pos (zero_lt_one.trans_le hn'.1), neg_re, ofReal_re,
            ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
          convert rpow_zeta_weight hn'.1 hn'.2 hσ using 2
          norm_num
          ring
        _ = Real.exp 1 * (harmonic N : ℝ) := by
          rw [← Finset.mul_sum, harmonic_eq_sum_Icc]
          push_cast
          rfl
        _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (Real.exp_pos _).le
    have hcoeff : b - a + 4 * N * L ≤ 10 * U * L := by
      dsimp [a, b]
      nlinarith only [hU, hL, mul_nonneg (sub_nonneg.mpr hNU) (show 0 ≤ L by linarith),
        mul_nonneg (show 0 ≤ U by linarith) (sub_nonneg.mpr hL)]
    simp_rw [P, s, zetaPartial_vertical]
    calc
      _ ≤ (b - a + 4 * N * L) *
          ∑ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-(σ : ℂ))‖ ^ 2 :=
        DirichletPolynomial.integral_norm_sq_le _ _ hab
      _ ≤ (10 * U * L) * (Real.exp 1 * L) :=
        mul_le_mul hcoeff hsums (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          (by positivity)
      _ = _ := by ring
  have hF : (∫ t in a..b, ‖F t‖ ^ 2) ≤ 4 * Real.pi * Real.exp 1 / N := by
    refine (integral_sq_mellin_fractTail hN0 hσ0 hab).trans ?_
    have hden : 1 / 2 ≤ 2 * σ := by linarith
    have hw := rpow_zeta_weight hN le_rfl hσ
    calc
      _ ≤ 2 * Real.pi * ((Real.exp 1 * (N : ℝ)⁻¹) / (1 / 2)) := by
        gcongr
      _ = _ := by ring
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) :
      ‖riemannZeta (s t)‖ ^ 2 ≤ 3 * (‖P t‖ ^ 2 + 16 + (4 * U) ^ 2 * ‖F t‖ ^ 2) := by
    have ht' := htpos ht
    have hs1 : s t ≠ 1 := zeta_ne_one_of_im_pos (by simpa [hsi] using ht')
    have him : t ≤ 3 * U := by linarith [ht.2]
    have hsn : ‖s t‖ ≤ 4 * U := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [hsr, hsi, abs_of_pos hσ0, abs_of_pos ht']
      linarith
    have hden : U / 2 ≤ ‖s t - 1‖ := by
      have h := abs_im_le_norm (s t - 1)
      rw [sub_im, one_im, sub_zero, hsi, abs_of_pos ht'] at h
      linarith [ht.1]
    have hnum : ‖(N : ℂ) ^ (1 - s t)‖ ≤ N := by
      rw [norm_natCast_cpow_of_pos hN0, sub_re, one_re, hsr]
      calc
        _ ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
        _ = _ := Real.rpow_one _
    have hpole : ‖(N : ℂ) ^ (1 - s t) / (s t - 1)‖ ≤ 4 := by
      rw [norm_div]
      refine (div_le_div₀ (Nat.cast_nonneg N) hnum (by positivity : 0 < U / 2) hden).trans ?_
      rw [div_le_iff₀ (by positivity : 0 < U / 2)]
      linarith
    have h := zeta_truncation hN0 (by rwa [hsr]) hs1
    have htri : ‖riemannZeta (s t)‖ ≤ ‖P t‖ + 4 + (4 * U) * ‖F t‖ := by
      rw [h]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add_right hpole _)) ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hsn (norm_nonneg _)
    have hsquare := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith only [hsquare, sq_nonneg (‖P t‖ - 4),
      sq_nonneg (‖P t‖ - (4 * U) * ‖F t‖), sq_nonneg (4 - (4 * U) * ‖F t‖)]
  have hiP : IntervalIntegrable (fun t => ‖P t‖ ^ 2) volume a b :=
    (hPcont.norm.pow 2).intervalIntegrable a b
  have hiF : IntervalIntegrable (fun t => (4 * U) ^ 2 * ‖F t‖ ^ 2) volume a b :=
    ((hFcont.norm.pow 2).const_mul ((4 * U) ^ 2)).intervalIntegrable a b
  have hic : IntervalIntegrable (fun _ : ℝ => (16 : ℝ)) volume a b := intervalIntegrable_const
  have hmean := intervalIntegral.integral_mono_on hab
    ((hzcont.norm.pow 2).intervalIntegrable_of_Icc hab)
    (((hiP.add hic).add hiF).const_mul 3) hpoint
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hiP.add hic) hiF,
    intervalIntegral.integral_add hiP hic, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, smul_eq_mul] at hmean
  have htail : (4 * U) ^ 2 * (4 * Real.pi * Real.exp 1 / N) ≤
      64 * Real.pi * Real.exp 1 * U := by
    rw [← mul_div_assoc, div_le_iff₀ hN']
    have hh := mul_le_mul_of_nonneg_left hUN
      (show 0 ≤ 64 * Real.pi * Real.exp 1 * U by positivity)
    convert hh using 1
    ring
  have hlen : b - a ≤ 2 * U := by dsimp [b, a]; linarith
  have hscale : U ≤ Real.exp 1 * U * L ^ 2 := by
    calc
      U ≤ Real.exp 1 * U := le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num))
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
  have hscale' : Real.exp 1 * U ≤ Real.exp 1 * U * L ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
  have hpi := mul_le_mul_of_nonneg_left hscale' Real.pi_pos.le
  calc
    _ ≤ 3 * (10 * Real.exp 1 * U * L ^ 2 + (2 * U) * 16 + 64 * Real.pi * Real.exp 1 * U) := by
      apply hmean.trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (add_le_add hP (mul_le_mul_of_nonneg_right hlen (by norm_num)))
        ((mul_le_mul_of_nonneg_left hF (sq_nonneg _)).trans htail)
    _ ≤ _ := by
      change _ ≤ (300 * (1 + Real.pi) * Real.exp 1) * U * L ^ 2
      nlinarith only [hU, hscale, hpi, mul_nonneg Real.pi_pos.le (show 0 ≤ Real.exp 1 * U * L ^ 2 by
        positivity)]

open Real (circleAverage circleAverage_def circleAverage_mono circleAverage_fun_smul
  norm_circleAverage_le_circleAverage_norm circleAverage_nonneg_of_nonneg)

-- Average over the centers of the circles by applying the vertical estimate at each angle.
private lemma circleAverage_zeta_at_good_height {U : ℝ} (hU : 4 ≤ U) {N : ℕ}
    (hUN : U ≤ N) (hNU : (N : ℝ) ≤ 2 * U) :
    let L := 1 + Real.log N
    let R := 3 / 2 + (4 * L)⁻¹
    ∃ T ∈ Ioo U (2 * U),
      circleAverage (fun z => ‖riemannZeta z‖) (2 + T * I) R ≤
        2 * (300 * (1 + Real.pi) * Real.exp 1 + 1) * L ^ 2 := by
  dsimp only
  let L := 1 + Real.log N
  have hL : 1 ≤ L := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ N)
    dsimp [L]
    linarith
  let δ := (4 * L)⁻¹
  let R := 3 / 2 + δ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1 / 4 := by
    dsimp only [δ]
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hR : 0 < R := by dsimp [R]; positivity
  have hR' : R ≤ 2 := by dsimp [R]; linarith
  let A := 300 * (1 + Real.pi) * Real.exp 1 + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hU' : U ≤ 2 * U := by linarith
  have hπ : 0 < 2 * Real.pi := by positivity
  let d := circleMap 0 R
  let Z : ℝ × ℝ → ℂ := fun p => 2 + p.1 * I + d p.2
  let g : ℝ → ℝ → ℝ := fun t θ => ‖riemannZeta (Z (t, θ))‖
  let G : ℝ → ℝ := fun t => ∫ θ in (0 : ℝ)..2 * Real.pi, g t θ
  have hd (θ : ℝ) : ‖d θ‖ = R := by
    simp [d, abs_of_pos hR]
  have hdi (θ : ℝ) : |(d θ).im| ≤ R := (abs_im_le_norm _).trans_eq (hd θ)
  have hZ : Continuous Z := by
    unfold Z
    have : Continuous d := continuous_circleMap _ _
    fun_prop
  have hg : ContinuousOn (Function.uncurry g) (Icc U (2 * U) ×ˢ Icc 0 (2 * Real.pi)) := by
    apply (zeta_continuousOn_upper.comp hZ.continuousOn ?_).norm
    intro p hp
    have ht : U ≤ p.1 := hp.1.1
    have him := abs_le.mp (hdi p.2)
    change 0 < (Z p).im
    simp [Z, mul_im]
    linarith
  have hi : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc U (2 * U))).prod (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hiG : IntervalIntegrable G volume U (2 * U) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hU']
    change Integrable _ (volume.restrict (Ioc U (2 * U)))
    simpa only [G, Function.uncurry, intervalIntegral.integral_of_le hπ.le]
      using hi.integral_prod_left
  have hshift (θ : ℝ) :
      (∫ t in U..2 * U, g t θ) ≤ A * U * L ^ 2 := by
    let σ := 2 + (d θ).re
    let v := (d θ).im
    have hrep (t : ℝ) : Z (t, θ) = σ + (t + v) * I := by
      apply Complex.ext <;> simp [Z, σ, v, mul_re, mul_im]
    have hσrange := abs_le.mp ((abs_re_le_norm (d θ)).trans_eq (hd θ))
    have hσ : 1 / 2 - δ ≤ σ := by dsimp [σ, R] at *; linarith
    have hσ' : σ ≤ 4 := by dsimp [σ]; linarith
    have hv := abs_le.mp (hdi θ)
    have hlow : U - 2 ≤ U + v := by dsimp [v]; linarith
    have hhigh : 2 * U + v ≤ 2 * U + 2 := by dsimp [v]; linarith
    let f : ℝ → ℝ := fun t => ‖riemannZeta (σ + t * I)‖
    have hcont : ContinuousOn f (Icc (U - 2) (2 * U + 2)) := by
      apply (zeta_continuousOn_upper.comp (by fun_prop) ?_).norm
      intro t ht
      have ht' := ht.1
      change 0 < ((σ : ℂ) + t * I).im
      simp [mul_im]
      linarith
    have hab : U - 2 ≤ 2 * U + 2 := by linarith
    have hm : (∫ t in U..2 * U, g t θ) ≤ ∫ t in U - 2..2 * U + 2, f t := by
      have heq (t : ℝ) : g t θ = f (t + v) := by
        dsimp only [g, f]
        rw [hrep, Complex.ofReal_add t v]
      simp_rw [heq]
      rw [intervalIntegral.integral_comp_add_right f v]
      exact intervalIntegral.integral_mono_interval hlow (by linarith) hhigh
        (Eventually.of_forall fun _ => norm_nonneg _) (hcont.intervalIntegrable_of_Icc hab)
    have hmean := integral_zeta_vertical hU hUN hNU hσ hσ'
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
    have hlin (t : ℝ) (ht : t ∈ Icc (U - 2) (2 * U + 2)) :
        f t ≤ (1 + (f t) ^ 2) / 2 := by nlinarith [sq_nonneg (f t - 1)]
    have hic : IntervalIntegrable (fun _ => (1 : ℝ)) volume (U - 2) (2 * U + 2) :=
      intervalIntegrable_const
    have hisq : IntervalIntegrable (fun t => (f t) ^ 2) volume (U - 2) (2 * U + 2) :=
      (hcont.pow 2).intervalIntegrable_of_Icc hab
    have hlin' := intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable_of_Icc hab)
      ((hic.add hisq).div_const 2) hlin
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add hic hisq,
      intervalIntegral.integral_const, smul_eq_mul, mul_one] at hlin'
    have hUn : 0 ≤ 300 * (1 + Real.pi) * Real.exp 1 * U * L ^ 2 := by positivity
    have hLen : 2 * U ≤ 2 * (U * L ^ 2) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hL2) (by norm_num)
    apply hm.trans (hlin'.trans ?_)
    dsimp [A]
    nlinarith only [hmean, hU, hUn, hLen]
  have hsum : (∫ t in U..2 * U, G t) ≤ 2 * Real.pi * (A * U * L ^ 2) := by
    have hswap := integral_integral_swap (f := g) hi
    simp only [← intervalIntegral.integral_of_le hU', ← intervalIntegral.integral_of_le hπ.le]
      at hswap
    dsimp only [G]
    rw [hswap]
    calc
      _ ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, A * U * L ^ 2 := by
        have hi' : IntervalIntegrable (fun θ => ∫ t in U..2 * U, g t θ) volume
            0 (2 * Real.pi) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hπ.le]
          change Integrable _ (volume.restrict (Ioc 0 (2 * Real.pi)))
          simpa only [Function.uncurry, intervalIntegral.integral_of_le hU']
            using hi.integral_prod_right
        exact intervalIntegral.integral_mono_on hπ.le hi' intervalIntegrable_const
          (fun θ _ => hshift θ)
      _ = _ := by simp [smul_eq_mul]; ring
  have hgood : ∃ T ∈ Ioo U (2 * U), G T ≤ 2 * Real.pi * (2 * A * L ^ 2) := by
    by_contra! h
    have hbig := intervalIntegral.integral_mono_on_of_le_Ioo hU' intervalIntegrable_const hiG
      (fun t ht => (h t ht).le)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbig
    have hpos : 0 < (2 * Real.pi) * (A * U * L ^ 2) := by positivity
    nlinarith only [hbig, hsum, hpos]
  obtain ⟨T, hT, hG⟩ := hgood
  refine ⟨T, hT, ?_⟩
  have hcircle (θ : ℝ) : Z (T, θ) = circleMap (2 + T * I) R θ := by
    simp [Z, d, circleMap]
  simp_rw [G, g, hcircle] at hG
  rw [circleAverage_def, smul_eq_mul]
  apply (mul_le_mul_of_nonneg_left hG (inv_nonneg.mpr hπ.le)).trans
  rw [← mul_assoc, inv_mul_cancel₀ hπ.ne', one_mul]

-- The horizontal segment is at least δ from the integration circle.
private lemma zeta_norm_le_circleAverage {T δ σ : ℝ} (hT : 4 ≤ T)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hσ : 1 / 2 ≤ σ) (hσ' : σ ≤ 2) :
    ‖riemannZeta (σ + T * I)‖ ≤
      ((3 / 2 + δ) / δ) * circleAverage (fun z => ‖riemannZeta z‖) (2 + T * I) (3 / 2 + δ) := by
  let c : ℂ := 2 + T * I
  let w : ℂ := σ + T * I
  let R := 3 / 2 + δ
  have hR : 0 < R := by dsimp [R]; positivity
  have hR' : R ≤ 2 := by dsimp [R]; linarith
  have hcim : c.im = T := by simp [c, mul_im]
  have hd : ‖w - c‖ ≤ 3 / 2 := by
    have hwc : w - c = ((σ - 2 : ℝ) : ℂ) := by push_cast; dsimp [c, w]; ring
    rw [hwc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have habs : |R| = R := abs_of_pos hR
  have hw : w ∈ Metric.ball c |R| := by
    rw [Metric.mem_ball, dist_eq_norm, habs]
    exact hd.trans_lt (by dsimp [R]; linarith)
  have hcb : Metric.closedBall c |R| ⊆ {z : ℂ | 0 < z.im} := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm, habs] at hz
    have h := abs_le.mp ((abs_im_le_norm _).trans hz)
    simp only [sub_im, hcim] at h
    change 0 < z.im
    linarith
  have hdiff : DiffContOnCl ℂ riemannZeta (Metric.ball c |R|) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by positivity)]
    exact fun z hz => (differentiableAt_riemannZeta
      (zeta_ne_one_of_im_pos (hcb hz))).differentiableWithinAt
  have hdist (z : ℂ) (hz : z ∈ Metric.sphere c |R|) : δ ≤ ‖z - w‖ := by
    rw [Metric.mem_sphere, dist_eq_norm, habs] at hz
    have h := norm_sub_le_norm_sub_add_norm_sub z w c
    rw [hz] at h
    dsimp [R] at h
    linarith
  let f : ℂ → ℂ := fun z => ((z - c) / (z - w)) • riemannZeta z
  have hζ := zeta_continuousOn_upper.mono (Metric.sphere_subset_closedBall.trans hcb)
  have hf : ContinuousOn f (Metric.sphere c |R|) :=
    (((continuous_id.sub continuous_const).continuousOn.div
      (continuous_id.sub continuous_const).continuousOn fun z hz =>
        norm_pos_iff.mp (hδ.trans_le (hdist z hz))).smul hζ)
  have hg : ContinuousOn (fun z => (R / δ) • ‖riemannZeta z‖) (Metric.sphere c |R|) :=
    hζ.norm.const_smul (R / δ)
  calc
    ‖riemannZeta w‖ = ‖circleAverage f c R‖ := by rw [hdiff.circleAverage_smul_div hw]
    _ ≤ circleAverage (fun z => ‖f z‖) c R := norm_circleAverage_le_circleAverage_norm
    _ ≤ circleAverage (fun z => (R / δ) • ‖riemannZeta z‖) c R := by
      apply circleAverage_mono hf.norm.circleIntegrable' hg.circleIntegrable'
      intro z hz
      have hz' := hz
      rw [Metric.mem_sphere, dist_eq_norm, habs] at hz'
      dsimp [f]
      rw [norm_mul, norm_div, hz']
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hR.le hδ (hdist z hz))
        (norm_nonneg _)
    _ = _ := circleAverage_fun_smul

private lemma zeta_norm_le_on_right {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s‖ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
  have hterm (n : ℕ) :
      ‖1 / (n + 1 : ℂ) ^ s‖ ≤ ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
    rw [← Nat.cast_succ, one_div, ← cpow_neg, norm_natCast_cpow_of_pos (Nat.succ_pos _), neg_re]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n)
    linarith
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith)]
  exact (norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm)).trans
    ((hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm).tsum_le_tsum hterm hsum)

end

@[expose] public section

open Polynomial
open Real (circleAverage circleAverage_nonneg_of_nonneg)

/-- **Ramachandra–Sankaranarayanan bound for $\zeta$ at a well-chosen height.** Let $\zeta$ be the
Riemann zeta function. There are real constants $C$ and $U_0$ such that for every real
$U \ge U_0$ there is a real number $T$ with $U < T < 2U$ such that for every real $\sigma \ge 1/2$,
$$
|\zeta(\sigma + iT)| \le \exp\bigl(C (\log \log U)^2\bigr) \quad \text{and} \quad
|\zeta(\sigma - iT)| \le \exp\bigl(C (\log \log U)^2\bigr).
$$

The source adds that this bound is $\ll U^{\varepsilon}$ for every $\varepsilon > 0$; that
consequence is not part of this statement.

Source: M. S. Datt, Ekta Soni, and A. Sankaranarayanan, *On the Asymptotic Formula for the
Gcd-Sum Function*, INTEGERS 26 (2026), Article A70, Lemma 7 (`integers-2026-A70-lem-7`). -/
public theorem exists_riemannZeta_norm_le_exp_loglog_sq :
    ∃ C U₀ : ℝ, ∀ U : ℝ, U₀ ≤ U → ∃ T ∈ Set.Ioo U (2 * U), ∀ σ : ℝ, 1 / 2 ≤ σ →
      ‖riemannZeta (σ + T * I)‖ ≤ Real.exp (C * Real.log (Real.log U) ^ 2) ∧
        ‖riemannZeta (σ - T * I)‖ ≤ Real.exp (C * Real.log (Real.log U) ^ 2)
 := by
  let A := 300 * (1 + Real.pi) * Real.exp 1 + 1
  let B := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ)
  let M := 432 * A + B + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 ≤ B := tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hM : 1 ≤ M := by dsimp [M]; linarith
  refine ⟨Real.log M + 3, max 4 (Real.exp (Real.exp 1)), fun U hU => ?_⟩
  have hU4 : 4 ≤ U := (le_max_left _ _).trans hU
  have hU0 : 0 < U := by linarith
  have hlog : Real.exp 1 ≤ Real.log U :=
    (Real.le_log_iff_exp_le hU0).mpr ((le_max_right _ _).trans hU)
  have hlog1 : 1 ≤ Real.log U := (Real.one_le_exp (by norm_num)).trans hlog
  have hlog2 : 1 ≤ Real.log (Real.log U) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr hlog
  let N := ⌈U⌉₊
  have hUN : U ≤ N := Nat.le_ceil U
  have hNU : (N : ℝ) ≤ 2 * U := by
    have h := Nat.ceil_lt_add_one hU0.le
    linarith
  let L := 1 + Real.log N
  let δ := (4 * L)⁻¹
  let R := 3 / 2 + δ
  have hL : 1 ≤ L := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ N)
    dsimp [L]
    linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1 / 4 := by
    dsimp only [δ]
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hR : R ≤ 2 := by dsimp [R]; linarith
  have hL' : L ≤ 3 * Real.log U := by
    have h := Real.log_le_log (hU0.trans_le hUN) hNU
    rw [Real.log_mul two_ne_zero hU0.ne'] at h
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    dsimp [L]
    linarith
  have hbound : M * Real.log U ^ 3 ≤
      Real.exp ((Real.log M + 3) * Real.log (Real.log U) ^ 2) := by
    have hM0 := zero_lt_one.trans_le hM
    have hmlog := Real.log_nonneg hM
    have hl0 : 0 < Real.log U := by positivity
    have he : Real.log M + 3 * Real.log (Real.log U) ≤
        (Real.log M + 3) * Real.log (Real.log U) ^ 2 := by
      have hsq := one_le_pow₀ (n := 2) hlog2
      have hsq' := mul_le_mul_of_nonneg_right hlog2 (by positivity : 0 ≤ Real.log (Real.log U))
      nlinarith only [hsq, hsq', mul_nonneg hmlog (sub_nonneg.mpr hsq)]
    have he' := Real.exp_le_exp.mpr he
    have hpow := Real.exp_natCast_mul 3 (Real.log (Real.log U))
    rw [Real.exp_log hl0] at hpow
    norm_num at hpow
    rwa [Real.exp_add, Real.exp_log hM0, hpow] at he'
  obtain ⟨T, hT, hgood⟩ := circleAverage_zeta_at_good_height hU4 hUN hNU
  refine ⟨T, hT, fun σ hσ => ?_⟩
  have hz : ‖riemannZeta (σ + T * I)‖ ≤ M * Real.log U ^ 3 := by
    rcases le_or_gt σ 2 with hσ' | hσ'
    · have hquot : R / δ ≤ 8 * L := by
        rw [div_le_iff₀ hδ]
        have heq : 8 * L * δ = 2 := by dsimp [δ]; field_simp; ring
        rwa [heq]
      have hgood' : circleAverage (fun z => ‖riemannZeta z‖) (2 + T * I) R ≤
          2 * A * L ^ 2 := hgood
      calc
        _ ≤ (R / δ) * circleAverage (fun z => ‖riemannZeta z‖) (2 + T * I) R :=
          zeta_norm_le_circleAverage (hU4.trans hT.1.le) hδ hδ' hσ hσ'
        _ ≤ (8 * L) * (2 * A * L ^ 2) := by
          apply mul_le_mul hquot hgood' (circleAverage_nonneg_of_nonneg fun _ _ => norm_nonneg _)
          positivity
        _ = (16 * A) * L ^ 3 := by ring
        _ ≤ (16 * A) * (3 * Real.log U) ^ 3 := by gcongr
        _ = (432 * A) * Real.log U ^ 3 := by ring
        _ ≤ _ := by dsimp [M]; gcongr; linarith
    · apply (zeta_norm_le_on_right (s := (σ : ℂ) + T * I) (by
        simpa [mul_re] using hσ'.le)).trans
      exact (show B ≤ M by dsimp [M]; linarith).trans
        (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hlog1))
  refine ⟨hz.trans hbound, ?_⟩
  have heq : (σ : ℂ) - T * I = conj ((σ : ℂ) + T * I) := by simp [sub_eq_add_neg]
  rw [heq, riemannZeta_conj, Complex.norm_conj]
  exact hz.trans hbound

end

end MetaMathlibExt
