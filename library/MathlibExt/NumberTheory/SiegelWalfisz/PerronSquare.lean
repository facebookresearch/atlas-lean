/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.LSeries.Convergence

/-!
# A Perron formula with the kernel `1/s²`

For $\sigma > 0$ and real $v$,
$$\frac{1}{2\pi}\int_{\mathbb{R}} \frac{e^{(\sigma + it)v}}{(\sigma + it)^2}\,dt = \max(v, 0),$$
which is Fourier inversion for $u \mapsto u e^{-\sigma u}$ on $u > 0$ (extended by $0$), whose
Fourier transform is $1/(\sigma + 2\pi i w)^2$. Integrating a Dirichlet series against this kernel
term by term (dominated by $\sum_n |a_n| n^{-\sigma}$) gives `sum_mul_log_eq_integral`:
$$\sum_{1 \le n \le x} a_n \log\frac{x}{n} =
\frac{x^\sigma}{2\pi}\int_{\mathbb{R}} F(\sigma + it)\frac{x^{it}}{(\sigma + it)^2}\,dt.$$

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Graduate Texts in Mathematics 74,
  Springer, 2000, Chapter 17.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SiegelWalfisz

open Complex MeasureTheory Filter Topology Set Real FourierTransform

/-- The integral of $u e^{-cu}$ over $(0, \infty)$ is $1/c^2$. -/
private lemma integral_Ioi_mul_cexp_neg {c : ℂ} (hc : 0 < c.re) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) * cexp (-(c * u)) = 1 / c ^ 2 := by
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  set F : ℝ → ℂ := fun u => -((u : ℂ) / c + 1 / c ^ 2) * cexp (-(c * u))
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F ((x : ℂ) * cexp (-(c * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => -(c * (u : ℂ))) (-c) x := by
      simpa using ((hasDerivAt_id (x : ℝ)).ofReal_comp.const_mul c).fun_neg
    have h2 : HasDerivAt (fun u : ℝ => -((u : ℂ) / c + 1 / c ^ 2)) (-(1 / c)) x := by
      simpa using (((hasDerivAt_id (x : ℝ)).ofReal_comp.div_const c).add_const (1 / c ^ 2)).fun_neg
    convert h2.mul h1.cexp using 1
    field_simp
    ring
  have hint : IntegrableOn (fun u : ℝ => (u : ℂ) * cexp (-(c * u))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := c.re) (by norm_num)
      one_pos hc
    refine (this.ofReal (𝕜 := ℂ)).norm.mono' ?_ ?_
    · exact (by fun_prop : Continuous fun u : ℝ => (u : ℂ) * cexp (-(c * u))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : (0 : ℝ) < u := hu
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        rpow_one, abs_of_pos hu', neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity), neg_mul]
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hdecay : Tendsto (fun u : ℝ => (u + 1) * Real.exp (-(c.re * u))) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hc)
      have h0 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp
        (tendsto_id.const_mul_atTop hc)
      have := (h1.div_const c.re).add h0
      simp only [Function.comp_def, pow_one, pow_zero, one_mul, id] at this
      rw [show (0 : ℝ) = 0 / c.re + 0 by simp]
      refine this.congr' (Eventually.of_forall fun u => ?_)
      field_simp
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 := hdecay.const_mul (1 / ‖c‖ + 1 / ‖c‖ ^ 2)
    rw [mul_zero] at h3
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
    filter_upwards [eventually_ge_atTop 1] with u hu
    have hu0 : (0 : ℝ) ≤ u := by linarith
    have hb : ‖(u : ℂ) / c + 1 / c ^ 2‖ ≤ (1 / ‖c‖ + 1 / ‖c‖ ^ 2) * (u + 1) := by
      calc ‖(u : ℂ) / c + 1 / c ^ 2‖ ≤ u / ‖c‖ + 1 / ‖c‖ ^ 2 := by
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            simp [Complex.norm_real, abs_of_nonneg hu0, norm_pow]
        _ ≤ (1 / ‖c‖ + 1 / ‖c‖ ^ 2) * (u + 1) := by
            have : 0 < ‖c‖ := norm_pos_iff.mpr hc0
            rw [div_eq_mul_one_div u]
            nlinarith [one_div_pos.mpr this, one_div_pos.mpr (pow_pos this 2)]
    have hn : ‖F u‖ = ‖(u : ℂ) / c + 1 / c ^ 2‖ * Real.exp (-(c.re * u)) := by
      simp only [F, norm_mul, norm_neg, Complex.norm_exp, neg_re, mul_re, ofReal_re, ofReal_im,
        mul_zero, sub_zero]
    rw [hn, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  simp [F]


/-- The function `u ↦ u e^{-σu}` on `u > 0`, extended by `0`. -/
private noncomputable def kerFun (σ : ℝ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator fun u => (u : ℂ) * cexp (-((σ : ℂ) * u))

private lemma kerFun_eq_max (σ u : ℝ) :
    kerFun σ u = ((max u 0 : ℝ) : ℂ) * cexp (-((σ : ℂ) * (max u 0 : ℝ))) := by
  by_cases hu : 0 < u
  · simp [kerFun, hu, max_eq_left hu.le]
  · simp [kerFun, hu, max_eq_right (not_lt.mp hu)]

private lemma continuous_kerFun (σ : ℝ) : Continuous (kerFun σ) := by
  rw [show kerFun σ = _ from funext (kerFun_eq_max σ)]
  fun_prop

private lemma integrable_kerFun {σ : ℝ} (hσ : 0 < σ) : Integrable (kerFun σ) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := σ) (by norm_num)
    one_pos hσ
  unfold kerFun
  rw [integrable_indicator_iff measurableSet_Ioi]
  refine (h.ofReal (𝕜 := ℂ)).norm.mono' ?_ ?_
  · exact (by fun_prop : Continuous fun u : ℝ =>
      (u : ℂ) * cexp (-((σ : ℂ) * u))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (0 : ℝ) < u := hu
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      rpow_one, abs_of_pos hu', neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity), neg_mul]

private lemma fourier_kerFun {σ : ℝ} (hσ : 0 < σ) (w : ℝ) :
    𝓕 (kerFun σ) w = 1 / ((σ : ℂ) + (2 * π * w : ℝ) * I) ^ 2 := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have : (fun v : ℝ => cexp (↑(-2 * π * v * w) * I) • kerFun σ v) =
      (Ioi (0 : ℝ)).indicator fun v => (v : ℂ) * cexp (-(((σ : ℂ) + (2 * π * w : ℝ) * I) * v)) := by
    funext v
    by_cases hv : 0 < v
    · simp only [kerFun, indicator_of_mem (show v ∈ Ioi 0 from hv), smul_eq_mul]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast; ring
    · simp [kerFun, hv]
  rw [this, integral_indicator measurableSet_Ioi]
  exact integral_Ioi_mul_cexp_neg (by simpa using hσ)

private lemma integrable_fourier_kerFun {σ : ℝ} (hσ : 0 < σ) :
    Integrable fun w : ℝ => 1 / ((σ : ℂ) + (2 * π * w : ℝ) * I) ^ 2 := by
  set m := min (σ ^ 2) ((2 * π) ^ 2)
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  have hne : ∀ w : ℝ, ((σ : ℂ) + (2 * π * w : ℝ) * I) ^ 2 ≠ 0 := fun w => by
    refine pow_ne_zero 2 fun h => ?_
    have := congrArg Complex.re h
    simp at this; linarith
  have hcont : Continuous fun w : ℝ => ((σ : ℂ) + (2 * π * w : ℝ) * I) ^ 2 := by fun_prop
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul m⁻¹)
    (continuous_const.div hcont hne).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [norm_div, norm_one, norm_pow]
  have hn : ‖(σ : ℂ) + (2 * π * w : ℝ) * I‖ ^ 2 = σ ^ 2 + (2 * π * w) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [hn, one_div]
  have h1 : m * (1 + w ^ 2) ≤ σ ^ 2 + (2 * π * w) ^ 2 := by
    have := min_le_left (σ ^ 2) ((2 * π) ^ 2)
    have := min_le_right (σ ^ 2) ((2 * π) ^ 2)
    nlinarith [sq_nonneg w]
  rw [← mul_inv]
  exact inv_anti₀ (by positivity) h1

/-- The kernel identity `∫ e^{(σ+it)v}/(σ+it)² dt = 2π max(v, 0)`. -/
private lemma integral_kernel {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    ∫ t : ℝ, cexp (((σ : ℂ) + t * I) * v) / ((σ : ℂ) + t * I) ^ 2 = 2 * π * max v 0 := by
  have hinv := (integrable_kerFun hσ).fourierInv_fourier_eq
    ((integrable_fourier_kerFun hσ).congr (Eventually.of_forall fun w =>
      (fourier_kerFun hσ w).symm)) (continuous_kerFun σ).continuousAt (v := v)
  rw [fourierInv_eq'] at hinv
  simp_rw [fourier_kerFun hσ] at hinv
  have hsub := Measure.integral_comp_mul_left
    (fun t : ℝ => cexp (((σ : ℂ) + t * I) * v) / ((σ : ℂ) + t * I) ^ 2) (2 * π)
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have key : (fun w : ℝ => cexp (((σ : ℂ) + ((2 * π * w : ℝ) : ℂ) * I) * v) /
      ((σ : ℂ) + ((2 * π * w : ℝ) : ℂ) * I) ^ 2) = fun w : ℝ =>
      cexp ((σ * v : ℝ) : ℂ) * (cexp (↑(2 * π * inner ℝ w v) * I) •
        (1 / ((σ : ℂ) + (2 * π * w : ℝ) * I) ^ 2)) := by
    funext w
    rw [smul_eq_mul, ← mul_assoc, ← Complex.exp_add, real_inner_eq_re_inner]
    simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    rw [mul_one_div]
    congr 2
    push_cast; ring
  simp only [key, integral_const_mul] at hsub
  rw [hinv, abs_inv, abs_of_pos h2pi, Complex.real_smul] at hsub
  have hfinal : cexp ((σ * v : ℝ) : ℂ) * kerFun σ v = ((max v 0 : ℝ) : ℂ) := by
    rw [kerFun_eq_max]
    by_cases hv : 0 ≤ v
    · rw [max_eq_left hv, mul_left_comm, ← Complex.exp_add]
      simp
    · simp [max_eq_right (le_of_lt (not_le.mp hv))]
  rw [hfinal] at hsub
  have : ∫ t : ℝ, cexp (((σ : ℂ) + t * I) * v) / ((σ : ℂ) + t * I) ^ 2 =
      (2 * π : ℝ) * ((max v 0 : ℝ) : ℂ) := by
    rw [hsub, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ h2pi.ne', ofReal_one, one_mul]
  rw [this]; push_cast; ring


private lemma term_mul_cpow_eq {a : ℕ → ℂ} {σ x : ℝ} (hx : 0 < x) (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    LSeries.term a ((σ : ℂ) + t * I) n * (x : ℂ) ^ ((t : ℂ) * I) / ((σ : ℂ) + t * I) ^ 2 =
      (a n * cexp (-((σ * Real.log x : ℝ) : ℂ))) *
        (cexp (((σ : ℂ) + t * I) * (Real.log (x / n) : ℝ)) / ((σ : ℂ) + t * I) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [LSeries.term_of_ne_zero hn, Real.log_div hx.ne' hn'.ne']
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hn'' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero hn'', Complex.cpow_def_of_ne_zero hx', ← ofReal_natCast,
    ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hn'.le]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← Complex.exp_neg]
  have : cexp (-(↑(Real.log ↑n) * (↑σ + ↑t * I))) * cexp (↑(Real.log x) * (↑t * I)) =
      cexp (-((σ * Real.log x : ℝ) : ℂ)) * cexp ((↑σ + ↑t * I) * ↑(Real.log x - Real.log ↑n)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc a n * cexp (-(↑(Real.log ↑n) * (↑σ + ↑t * I))) * cexp (↑(Real.log x) * (↑t * I)) *
        ((↑σ + ↑t * I) ^ 2)⁻¹
      = a n * (cexp (-(↑(Real.log ↑n) * (↑σ + ↑t * I))) * cexp (↑(Real.log x) * (↑t * I))) *
        ((↑σ + ↑t * I) ^ 2)⁻¹ := by ring
    _ = _ := by rw [this]; ring

/-- **Perron's formula with the kernel $1/s^2$.** If $\sigma > 0$ and the Dirichlet series
$F(s) = \sum_n a_n n^{-s}$ converges absolutely at $\sigma$, then for every $x > 0$
$$\sum_{1 \le n \le x} a_n \log\frac{x}{n} =
\frac{x^\sigma}{2\pi} \int_{\mathbb{R}} F(\sigma + it) \frac{x^{it}}{(\sigma + it)^2}\,dt.$$

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 17. -/
theorem sum_mul_log_eq_integral {a : ℕ → ℂ} {σ : ℝ} (hσ : 0 < σ) (ha : LSeriesSummable a σ)
    {x : ℝ} (hx : 0 < x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (Real.log (x / n) : ℂ) =
      ((x : ℂ) ^ (σ : ℂ) / (2 * π)) *
        ∫ t : ℝ, LSeries a (σ + t * I) * (x : ℂ) ^ ((t : ℂ) * I) / ((σ : ℂ) + t * I) ^ 2 := by
  set K : ℝ → ℂ := fun t => 1 / ((σ : ℂ) + t * I) ^ 2
  set F : ℕ → ℝ → ℂ := fun n t =>
    LSeries.term a ((σ : ℂ) + t * I) n * (x : ℂ) ^ ((t : ℂ) * I) / ((σ : ℂ) + t * I) ^ 2
  have hne : ∀ t : ℝ, ((σ : ℂ) + t * I) ^ 2 ≠ 0 := fun t => by
    refine pow_ne_zero 2 fun h => ?_
    have := congrArg Complex.re h
    simp at this; linarith
  -- integrability of the kernel modulus
  have hKint : Integrable fun t : ℝ => ‖((σ : ℂ) + t * I) ^ 2‖⁻¹ := by
    set m := min (σ ^ 2) 1
    have hm : 0 < m := lt_min (by positivity) one_pos
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul m⁻¹)
      ((by fun_prop : Continuous fun t : ℝ => ((σ : ℂ) + t * I) ^ 2).norm.inv₀
        fun t => norm_ne_zero_iff.mpr (hne t)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity), norm_pow]
    have hn : ‖(σ : ℂ) + t * I‖ ^ 2 = σ ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    rw [hn, ← mul_inv]
    have h1 : m * (1 + t ^ 2) ≤ σ ^ 2 + t ^ 2 := by
      have := min_le_left (σ ^ 2) 1
      have := min_le_right (σ ^ 2) 1
      nlinarith [sq_nonneg t]
    exact inv_anti₀ (by positivity) h1
  have hnormF : ∀ n t, ‖F n t‖ = ‖LSeries.term a σ n‖ * ‖((σ : ℂ) + t * I) ^ 2‖⁻¹ := by
    intro n t
    have h1 : ‖LSeries.term a ((σ : ℂ) + t * I) n‖ = ‖LSeries.term a σ n‖ := by
      simp [LSeries.norm_term_eq]
    have h2 : ‖(x : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
    simp only [F, norm_mul, h1, h2, mul_one, div_eq_mul_inv, norm_inv]
  have hFcont : ∀ n, Continuous (F n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [F, LSeries.term_zero, zero_mul, zero_div]; exact continuous_const
    · have : F n = fun t : ℝ => (a n * cexp (-((σ * Real.log x : ℝ) : ℂ))) *
          (cexp (((σ : ℂ) + (t : ℂ) * I) * (Real.log (x / n) : ℝ)) /
            ((σ : ℂ) + (t : ℂ) * I) ^ 2) :=
        funext fun t => term_mul_cpow_eq hx t hn
      rw [this]
      exact continuous_const.mul ((by fun_prop : Continuous fun t : ℝ =>
        cexp (((σ : ℂ) + t * I) * (Real.log (x / n) : ℝ))).div (by fun_prop) hne)
  have hFint : ∀ n, Integrable (F n) := fun n =>
    (hKint.const_mul ‖LSeries.term a σ n‖).mono' (hFcont n).aestronglyMeasurable
      (Eventually.of_forall fun t => (hnormF n t).le)
  have hsum : Summable fun n => ∫ t, ‖F n t‖ := by
    simp_rw [hnormF, integral_const_mul]
    exact ha.norm.mul_right _
  have hfub := integral_tsum_of_summable_integral_norm hFint hsum
  -- the integrand is the tsum of F
  have hLS : (fun t : ℝ => LSeries a (σ + t * I) * (x : ℂ) ^ ((t : ℂ) * I) /
      ((σ : ℂ) + t * I) ^ 2) = fun t => ∑' n, F n t := by
    funext t
    simp only [F, LSeries, div_eq_mul_inv, tsum_mul_right]
  rw [hLS, ← hfub]
  -- compute each integral
  have hIn : ∀ n, ∫ t, F n t = if n = 0 then 0 else
      a n * cexp (-((σ * Real.log x : ℝ) : ℂ)) * (2 * π * max (Real.log (x / n)) 0) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · simp only [hn, ite_false]
      simp_rw [F, term_mul_cpow_eq hx _ hn]
      rw [integral_const_mul, integral_kernel hσ]
  simp_rw [hIn]
  -- the tsum is a finite sum
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
  swap
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hnx : x < n := by
        by_contra h
        exact hn (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0,
          Nat.le_floor (not_lt.mp h)⟩)
      have : Real.log (x / n) < 0 :=
        Real.log_neg (by positivity) ((div_lt_one (by positivity)).mpr hnx)
      simp [hn0, max_eq_right this.le]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hn
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hnle : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hnx
  have hlog : 0 ≤ Real.log (x / n) := Real.log_nonneg ((one_le_div hnpos).mpr hnle)
  simp only [hn0, ite_false, max_eq_left hlog]
  have hxσ : (x : ℂ) ^ (σ : ℂ) * cexp (-((σ * Real.log x : ℝ) : ℂ)) = 1 := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.exp_add,
      ← Complex.ofReal_log hx.le]
    push_cast; ring_nf; exact Complex.exp_zero
  have hpi : (2 * (π : ℂ)) ≠ 0 := by
    have := Real.pi_pos; exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  calc a n * (Real.log (x / n) : ℂ)
      = a n * (Real.log (x / n) : ℂ) *
          ((x : ℂ) ^ (σ : ℂ) * cexp (-((σ * Real.log x : ℝ) : ℂ))) := by
        rw [hxσ, mul_one]
    _ = _ := by field_simp

end MathlibExt.NumberTheory.SiegelWalfisz
