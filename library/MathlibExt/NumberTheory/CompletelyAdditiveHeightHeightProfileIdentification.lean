/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import MathlibExt.NumberTheory.BalLogarithmicIntegralSum
public import MathlibExt.NumberTheory.CompletelyAdditiveHeight
public import MathlibExt.NumberTheory.CompletelyAdditiveHeight.Iterative
public import MathlibExt.NumberTheory.CompletelyAdditiveHeightIsGreatestPrimeIndexHeightLevel
public import MathlibExt.NumberTheory.CompletelyAdditiveHeightExistsHeightFunctionWithProfile
public import MathlibExt.NumberTheory.CompletelyAdditiveHeightSumHeightAsymptotic
public import MathlibExt.NumberTheory.CompletelyAdditiveHeight.ProfileSimplePole
public import MathlibExt.NumberTheory.CompletelyAdditiveHeightMatulaMin
public import MathlibExt.NumberTheory.CompletelyAdditiveHeightMatulaIsGreatestLevel
public import MathlibExt.NumberTheory.CompletelyAdditiveHeightCanonicalSeqAverageOrder
public import MathlibExt.NumberTheory.CompletelyAdditiveHeightCanonicalSeqPlanePartitionProfileGrowth

import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.LSeries.SumCoeff
import MathlibExt.Analysis.LaplaceTransform.ExponentialBound
import MathlibExt.Analysis.LaplaceTransform.BasicProperties
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Identifying a height profile

`MetaMathlibExt.heightProfile_identification` recovers the prime profile from level growth.

The pole gives a power law for the cumulative prime count. Integrating that count against
an exponential kernel and expanding the logarithm of the Euler product gives the leading
term of the log partition function. A single level bounds this function from below.
Weighted AM–GM bounds it from above, with matching constants in the limit.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter

section Helpers

open Asymptotics MeasureTheory Set Topology

-- Adapt the Fourier windows of MathlibExt.NumberTheory.RaikovTauberian to logarithmic
-- time scaled by the pole position. Polynomial growth gives Laplace convergence even
-- where the numerator vanishes.
private lemma real_series_value (a : ℕ → ℝ) (s : ℝ) :
    LSeries (fun n => (a n : ℂ)) s =
      ((∑' n : ℕ, if n = 0 then 0 else a n / (n : ℝ) ^ s : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, ite_eq_right hn, Complex.ofReal_div,
      Complex.ofReal_cpow (Nat.cast_nonneg n)]
    simp

private noncomputable def remainderQuotient (G : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => G
  | n + 1 => dslope (remainderQuotient G n) 0

private lemma differentiableOn_remainderQuotient {G : ℂ → ℂ} {U : Set ℂ}
    (hU : U ∈ 𝓝 0) (hG : DifferentiableOn ℂ G U) (n : ℕ) :
    DifferentiableOn ℂ (remainderQuotient G n) U := by
  induction n with
  | zero => exact hG
  | succ n ih => exact (Complex.differentiableOn_dslope hU).mpr ih

private lemma remainder_expansion (G : ℂ → ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    G z = (∑ j ∈ Finset.range n, remainderQuotient G j 0 * z ^ j) +
      remainderQuotient G n z * z ^ n := by
  induction n with
  | zero => simp [remainderQuotient]
  | succ n ih =>
    have hq : remainderQuotient G (n + 1) z * z =
        remainderQuotient G n z - remainderQuotient G n 0 := by
      rw [remainderQuotient, dslope_of_ne _ hz, slope_def_field, sub_zero, div_mul_cancel₀ _ hz]
    conv_lhs => rw [ih]
    rw [Finset.sum_range_succ, pow_succ]
    linear_combination -(z ^ n) * hq

private lemma singular_expansion (G : ℂ → ℂ) (n : ℕ) (β : ℝ) {z : ℂ} (hz : z ≠ 0) :
    G z / z ^ (β : ℂ) =
      (∑ j ∈ Finset.range n, remainderQuotient G j 0 * z ^ ((j : ℂ) - β)) +
        remainderQuotient G n z * z ^ ((n : ℂ) - β) := by
  conv_lhs => rw [remainder_expansion G n hz]
  rw [add_div, Finset.sum_div]
  simp only [Complex.cpow_sub _ _ hz, Complex.cpow_natCast, mul_div_assoc]

/-! ### Decay on the two rays of the imaginary axis -/

private lemma fourier_interval_decay {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℂ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hi : IntervalIntegrable f' volume a b) {d : ℝ} (hd₁ : ‖d‖ = 1) :
    (fun u : ℝ => ∫ t in a..b, f t * Complex.exp ((u : ℂ) * d * Complex.I * t))
      =O[atTop] (fun u : ℝ => u⁻¹) := by
  refine isBigO_iff.mpr ⟨‖f b‖ + ‖f a‖ + ∫ t in a..b, ‖f' t‖, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  let k : ℂ := (u : ℂ) * d * Complex.I
  let E (t : ℝ) := Complex.exp (k * t)
  have hk : ‖k‖ = u := by simp only [k, norm_mul, Complex.norm_I, Complex.norm_real, hd₁,
    Real.norm_of_nonneg hu.le, mul_one]
  have hE (t : ℝ) : ‖E t‖ = 1 := by simp [E, k, Complex.norm_exp, Complex.mul_re]
  have hcE : Continuous E := by dsimp [E]; fun_prop
  have hdE (t : ℝ) : HasDerivAt E (E t * k) t := by
    simpa [E] using ((((hasDerivAt_id t).ofReal_comp).const_mul k).cexp)
  have hdI : IntervalIntegrable (fun t => f' t * E t) volume a b :=
    hi.mul_continuousOn hcE.continuousOn
  have hpI : IntervalIntegrable (fun t => f t * E t) volume a b :=
    (hc.mul hcE.continuousOn).intervalIntegrable_of_Icc hab
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hc.mul hcE.continuousOn)
    (f' := fun t => f' t * E t + (f t * E t) * k)
    (fun t ht => ((hd t ht).mul (hdE t)).congr_deriv (by ring))
    (hdI.add (hpI.mul_const k))
  rw [intervalIntegral.integral_add hdI (hpI.mul_const k), intervalIntegral.integral_mul_const]
    at he
  have hI : ‖∫ t in a..b, f' t * E t‖ ≤ ∫ t in a..b, ‖f' t‖ := by
    simpa only [norm_mul, hE, mul_one] using
      intervalIntegral.norm_integral_le_integral_norm (f := fun t => f' t * E t) hab
  have he' : (∫ t in a..b, f t * E t) * k = f b * E b - f a * E a - ∫ t in a..b, f' t * E t := by
    simp only [Pi.mul_apply] at he
    linear_combination he
  have hle := (norm_sub_le (f b * E b - f a * E a) (∫ t in a..b, f' t * E t)).trans
    (add_le_add (norm_sub_le _ _) hI)
  rw [← he', norm_mul, hk, norm_mul, norm_mul, hE, hE, mul_one, mul_one] at hle
  change ‖∫ t in a..b, f t * E t‖ ≤ _ * ‖u⁻¹‖
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hu.le), ← div_eq_mul_inv, le_div_iff₀ hu]
  exact hle

private lemma boundary_ray_decay {b γ : ℝ} (hb : 0 ≤ b) (hγ₀ : 0 ≤ γ)
    {q q' : ℝ → ℂ} (hc : ContinuousOn q (Icc 0 b)) (hc' : ContinuousOn q' (Icc 0 b))
    (hd : ∀ t ∈ Ioo 0 b, HasDerivAt q (q' t) t) {d : ℝ} (hd₁ : ‖d‖ = 1) :
    (fun u : ℝ => ∫ t in (0 : ℝ)..b,
      (q t * (t ^ γ : ℝ)) * Complex.exp ((u : ℂ) * d * Complex.I * t))
      =O[atTop] (fun u : ℝ => u⁻¹) := by
  rcases hγ₀.eq_or_lt with h | hγ
  · subst γ
    simpa only [Real.rpow_zero, Complex.ofReal_one, mul_one] using
      fourier_interval_decay hb hc hd (hc'.intervalIntegrable_of_Icc hb) hd₁
  have hp : Continuous (fun t : ℝ => ((t ^ γ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_rpow_const hγ.le)
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (γ - 1)) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hq : ContinuousOn q (uIcc 0 b) := by simpa only [uIcc_of_le hb] using hc
  have hcD : IntervalIntegrable (fun t : ℝ => q' t * (t ^ γ : ℝ) + q t * (γ * t ^ (γ - 1) : ℝ))
      volume 0 b := by
    apply IntervalIntegrable.add ((hc'.mul hp.continuousOn).intervalIntegrable_of_Icc hb)
    have hC : IntervalIntegrable (fun t : ℝ => ((γ * t ^ (γ - 1) : ℝ) : ℂ)) volume 0 b :=
      ⟨(hi.const_mul γ).1.ofReal, (hi.const_mul γ).2.ofReal⟩
    exact hC.continuousOn_mul hq
  exact fourier_interval_decay hb (hc.mul hp.continuousOn) (f' := fun t : ℝ =>
      q' t * (t ^ γ : ℝ) + q t * (γ * t ^ (γ - 1) : ℝ)) (fun t ht =>
        (hd t ht).mul (Real.hasDerivAt_rpow_const (p := γ) (Or.inl ht.1.ne')).ofReal_comp) hcD hd₁

private lemma inv_littleO_main_scale {β : ℝ} (hβ : 0 < β) :
    (fun t : ℝ => t⁻¹) =o[atTop] (fun u : ℝ => u ^ (β - 1)) := by
  rw [isLittleO_iff]
  intro c hc₀
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_rpow_neg_atTop hβ).eventually_le_const hc₀]
    with x hx hxc
  have he : x ^ (-β) * x ^ (β - 1) = x⁻¹ := by
    rw [← Real.rpow_add hx, show -β + (β - 1) = -1 by ring, Real.rpow_neg_one]
  simpa only [Real.norm_of_nonneg (inv_nonneg.mpr hx.le),
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
    he] using mul_le_mul_of_nonneg_right hxc (Real.rpow_nonneg hx.le (β - 1))

/-! ### The summatory profile and its Gamma models -/

private lemma rankin_bound {f : ℕ → ℂ} {r : ℝ} (hr : 0 ≤ r) (hs : LSeriesSummable f r) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, f k‖ ≤ (∑' k, ‖LSeries.term f r k‖) * (n : ℝ) ^ r := by
  let w (k : ℕ) := ‖LSeries.term f r k‖
  have hw : Summable w := hs.norm
  calc ‖∑ k ∈ Finset.Icc 1 n, f k‖ ≤ ∑ k ∈ Finset.Icc 1 n, ‖f k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 n, w k * (n : ℝ) ^ r := by
      refine Finset.sum_le_sum fun k hkn => ?_
      obtain ⟨hk, hkn⟩ := Finset.mem_Icc.mp hkn
      have hk₀ : 0 < k := hk
      have hkR : (0 : ℝ) < k := by exact_mod_cast hk₀
      calc ‖f k‖ = w k * (k : ℝ) ^ r := by
            dsimp only [w]
            rw [LSeries.term_of_ne_zero hk₀.ne', norm_div, Complex.norm_natCast_cpow_of_pos hk₀]
            exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hkR r).ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hkR.le (by exact_mod_cast hkn) hr)
          (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hw.sum_le_tsum _ (fun _ _ => norm_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg n) r)

private lemma sum_growth {f : ℕ → ℂ} {r : ℝ} (hr : 0 ≤ r) (hs : LSeriesSummable f r) :
    (fun n => ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] fun n : ℕ => (n : ℝ) ^ r := by
  refine IsBigO.of_bound (∑' k, ‖LSeries.term f r k‖) (Eventually.of_forall fun n => ?_)
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r)]
    using rankin_bound hr hs n

private noncomputable def summatoryProfile (ρ : ℝ) (a : ℕ → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (-(t : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp (t / ρ)⌋₊, (a k : ℂ)

private lemma lseries_eq_mul_laplace {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → ℝ}
    (hconv : ∀ s : ℂ, ρ < s.re → LSeriesSummable (fun n => (a n : ℂ)) s)
    {z : ℂ} (hz : 0 < z.re) :
    LSeries (fun n => (a n : ℂ)) ((ρ : ℂ) * (1 + z)) =
      (1 + z) * laplace (summatoryProfile ρ a) z := by
  let s := (ρ : ℂ) * (1 + z)
  let r := ρ * (1 + z.re / 2)
  have hr : ρ < r := by dsimp [r]; nlinarith
  have hs : r < s.re := by simp [r, s]; nlinarith
  let f (n : ℕ) := (a n : ℂ)
  let J (x : ℝ) := (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, f k) * (x : ℂ) ^ (-(s + 1))
  have hL : LSeries f s = s * ∫ x in Ioi (1 : ℝ), J x :=
    LSeries_eq_mul_integral f (hρ.le.trans hr.le) hs (hconv s (hr.trans hs))
      (sum_growth (hρ.le.trans hr.le) (hconv (r : ℂ) hr))
  have hsub := integral_comp_exp_Ioi J 0
  rw [Real.exp_zero] at hsub
  have hscale := integral_comp_mul_left_Ioi'
    (fun t : ℝ => Complex.exp (-z * t) * summatoryProfile ρ a t) 0 hρ
  rw [mul_zero, Complex.real_smul] at hscale
  rw [hL, ← hsub, laplace]
  simp only [smul_eq_mul]
  rw [← hscale]
  change (ρ : ℂ) * (1 + z) * _ = _
  rw [mul_comm (ρ : ℂ) (1 + z), mul_assoc]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [summatoryProfile, mul_div_cancel_left₀ _ hρ.ne']
  have hpow : ((Real.exp t : ℝ) : ℂ) ^ (-(s + 1)) = Complex.exp (t * (-(s + 1))) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos t).ne'),
      ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
  simp only [J, Complex.real_smul, f]
  rw [hpow, Complex.ofReal_exp]
  have he : Complex.exp (t : ℂ) * Complex.exp (t * (-(s + 1))) =
      Complex.exp (-z * ↑(ρ * t)) * Complex.exp (-↑(ρ * t)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp [s]
    push_cast
    ring
  linear_combination (∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, (a k : ℂ)) * he

private lemma boundary_remainder_continuous {G : ℂ → ℂ} {V : Set ℂ}
    (hV : IsOpen V) (hV₀ : {z : ℂ | 0 ≤ z.re} ⊆ V) (hG : DifferentiableOn ℂ G V)
    {n : ℕ} {β : ℝ} (hβ : β ≤ n) :
    ContinuousOn (fun z : ℂ => remainderQuotient G n z * z ^ ((n : ℂ) - β))
      {z : ℂ | 0 ≤ z.re} := by
  have hq := (differentiableOn_remainderQuotient (hV.mem_nhds (hV₀ (by simp))) hG n).continuousOn
  apply (hq.mono hV₀).mul
  rcases hβ.eq_or_lt with h | h
  · rw [h]
    simp [continuousOn_const]
  · intro z hz
    exact (Complex.continuousAt_cpow_const_of_re_pos (Or.inl hz)
      (by simpa using sub_pos.mpr h : 0 < ((n : ℂ) - β).re)).continuousWithinAt

private noncomputable def powerProfile (p : ℝ) (t : ℝ) : ℂ := (t ^ (p - 1) : ℝ)

private lemma powerProfile_locallyIntegrable {p : ℝ} (hp : 0 < p) :
    LocallyIntegrableOn (powerProfile p) (Ici (0 : ℝ)) := by
  rw [locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed]
  intro K hK hc
  obtain ⟨B, hB⟩ := hc.bddAbove
  have hI : IntervalIntegrable (fun t : ℝ => t ^ (p - 1)) volume 0 (max 0 B) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hC : IntegrableOn (powerProfile p) (Ioc 0 (max 0 B)) := hI.1.ofReal
  have hCC : IntegrableOn (powerProfile p) (Icc 0 (max 0 B)) := by
    rwa [integrableOn_Icc_iff_integrableOn_Ioc]
  exact hCC.mono_set fun t ht => ⟨hK ht, (hB ht).trans (le_max_right _ _)⟩

private lemma analyticOnNhd_powerLaplace {p : ℝ} (hp : 0 < p) :
    AnalyticOnNhd ℂ (laplace (powerProfile p)) {z : ℂ | 0 < z.re} := by
  intro z hz
  let b := z.re / 2
  have hb : 0 < b := half_pos hz
  have hO : powerProfile p =O[atTop] (fun t : ℝ => Real.exp (b * t)) := by
    simpa only [isBigO_iff, powerProfile, Complex.norm_real] using
      (isLittleO_rpow_exp_pos_mul_atTop (p - 1) hb).isBigO
  have hOp : IsOpen {s : ℂ | b < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hm : z ∈ {s : ℂ | b < s.re} := by
    change z.re / 2 < z.re
    exact half_lt_self hz
  exact ((differentiableOn_laplace_of_isBigO_exp _ b (powerProfile_locallyIntegrable hp)
    hO).analyticOnNhd
    hOp) z hm

private lemma gamma_laplace {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.re) :
    laplace (powerProfile p) z = Complex.Gamma p * z ^ (-(p : ℂ)) := by
  have hreal (r : ℝ) (hr : 0 < r) :
      laplace (powerProfile p) r = Complex.Gamma p * (r : ℂ) ^ (-(p : ℂ)) := by
    rw [laplace]
    have he := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (p : ℂ)) hp hr
    rw [Complex.cpow_neg, ← Complex.inv_cpow_ofReal_nonneg hr.le, ← one_div, mul_comm]
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi (g := fun t : ℝ =>
      (t : ℂ) ^ ((p : ℂ) - 1) * Complex.exp (-((r : ℂ) * t))) (fun t ht => ?_)) he
    rw [powerProfile, Complex.ofReal_cpow (le_of_lt ht), Complex.ofReal_sub, Complex.ofReal_one,
      smul_eq_mul, neg_mul, mul_comm]
  have hdiff : AnalyticOnNhd ℂ (fun z : ℂ => Complex.Gamma p * z ^ (-(p : ℂ)))
      {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro w hw
    have hs : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := assumption)
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
      laplace (powerProfile p) z = Complex.Gamma p * z ^ (-(p : ℂ)) := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have h := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
        simpa using h
      · filter_upwards [self_mem_nhdsWithin] with x hx
        change (x : ℂ) ≠ 1
        exact_mod_cast ne_of_gt (show 1 < x from hx)
    apply ht.frequently
    apply Filter.Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hreal x (zero_lt_one.trans hx)
  have h1 : (1 : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp
  exact (analyticOnNhd_powerLaplace hp).eqOn_of_preconnected_of_frequently_eq hdiff
    (convex_halfSpace_re_gt 0).isPreconnected h1 hfreq hz

private noncomputable def modelProfile (G : ℂ → ℂ) (β : ℝ) : ℝ → ℂ :=
  ∑ j ∈ Finset.range ⌈β⌉₊, fun t =>
    (remainderQuotient G j 0 / Complex.Gamma (β - j)) * powerProfile (β - j) t

private lemma hasLaplace_model (G : ℂ → ℂ) (β : ℝ) {z : ℂ} (hz : 0 < z.re) :
    HasLaplace (modelProfile G β) z
      (∑ j ∈ Finset.range ⌈β⌉₊, remainderQuotient G j 0 * z ^ ((j : ℂ) - β)) := by
  have hf {j : ℕ} (hj : j ∈ Finset.range ⌈β⌉₊) :
      HasLaplace (fun t => remainderQuotient G j 0 / Complex.Gamma (β - j) * powerProfile (β - j) t)
        z (remainderQuotient G j 0 * z ^ ((j : ℂ) - β)) := by
    have hp : 0 < β - j := sub_pos.mpr (Nat.lt_ceil.mp (Finset.mem_range.mp hj))
    have he := gamma_laplace hp hz
    have hn : Complex.Gamma ((β - j : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.Gamma_ofReal]
      exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hp).ne'
    have hZ : z ≠ 0 := fun h => by simp [h] at hz
    have hC : LaplaceConvergent (powerProfile (β - j)) z := by
      apply Integrable.of_integral_ne_zero
      change laplace _ _ ≠ 0
      rw [he]
      exact mul_ne_zero hn (Complex.cpow_ne_zero_iff.mpr (Or.inl hZ))
    have h := hasLaplace_const_smul hC (remainderQuotient G j 0 / Complex.Gamma (β - j))
    simp only [he, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_natCast, neg_sub] at h hn
    rwa [← mul_assoc, div_mul_cancel₀ _ hn] at h
  have hsum (s : Finset ℕ) (hs : s ⊆ Finset.range ⌈β⌉₊) :
      HasLaplace (∑ j ∈ s, fun t => remainderQuotient G j 0 / Complex.Gamma (β - j) *
        powerProfile (β - j) t) z (∑ j ∈ s, remainderQuotient G j 0 * z ^ ((j : ℂ) - β)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hasLaplace_zero (E := ℂ) z
    | insert a s ha ih =>
      have h₁ := hf (hs (Finset.mem_insert_self a s))
      have h₂ := ih (Finset.Subset.trans (Finset.subset_insert a s) hs)
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      simpa only [h₁.2, h₂.2] using hasLaplace_add h₁.1 h₂.1
  exact hsum _ (Finset.Subset.refl _)

private noncomputable def shiftedNumerator (H : ℂ → ℂ) (z : ℂ) := H (1 + z) / (1 + z)

private lemma norm_sum_terms {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (r : ℝ) :
    (∑' k, ‖LSeries.term (fun n => (a n : ℂ)) r k‖) = ‖LSeries (fun n => (a n : ℂ)) r‖ := by
  rw [real_series_value, Complex.norm_real, Real.norm_of_nonneg]
  · apply tsum_congr
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp only [LSeries.term_of_ne_zero hk, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (ha k), Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hk),
        Complex.ofReal_re, ite_eq_right hk]
  · apply tsum_nonneg
    intro n
    have := ha n
    split_ifs <;> positivity

private noncomputable def realSum (ρ : ℝ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊Real.exp (t / ρ)⌋₊, a k

private lemma realSum_mono {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    Monotone (realSum ρ a) := by
  intro x y h
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (Nat.floor_mono (Real.exp_le_exp.mpr (
      div_le_div_of_nonneg_right h hρ.le))))
    (fun k _ _ => ha k)

private noncomputable def realProfile (ρ : ℝ) (a : ℕ → ℝ) (t : ℝ) := Real.exp (-t) * realSum ρ a t

private lemma summatory_eq_real {ρ : ℝ} (a : ℕ → ℝ) (t : ℝ) :
    summatoryProfile ρ a t = ((realProfile ρ a t : ℝ) : ℂ) := by
  simp [summatoryProfile, realProfile, realSum]

private lemma summatory_locallyIntegrable {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    LocallyIntegrableOn (summatoryProfile ρ a) (Ici 0) := by
  rw [locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed]
  intro S hS hc
  obtain ⟨B, hB⟩ := hc.bddAbove
  have hmeas : Measurable (realProfile ρ a) :=
    (Real.measurable_exp.comp measurable_neg).mul (realSum_mono hρ ha).measurable
  have hC : IntegrableOn (fun _ : ℝ => realSum ρ a B) S := integrableOn_const hc.measure_lt_top.ne
  apply hC.mono' (by simpa only [funext (summatory_eq_real (ρ := ρ) a), Function.comp_def] using
    (Complex.continuous_ofReal.measurable.comp hmeas).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) hc.measurableSet] with t ht
  rw [summatory_eq_real, Complex.norm_real, Real.norm_of_nonneg (by
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => ha i) :
      0 ≤ realProfile ρ a t)]
  exact (mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => ha i) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (hS ht)))).trans (realSum_mono hρ ha (hB ht))

private lemma profile_polynomial_growth {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {β : ℝ} {H : ℂ → ℂ}
    (hc : ContinuousAt H 1)
    (hconv : ∀ s : ℂ, ρ < s.re → LSeriesSummable (fun n => (a n : ℂ)) s)
    (hF : ∀ s : ℂ, 1 < s.re → LSeries (fun n => (a n : ℂ)) ((ρ : ℂ) * s) =
      H s / (s - 1) ^ (β : ℂ)) :
    summatoryProfile ρ a =O[atTop] fun t : ℝ => t ^ β := by
  have hl : Tendsto (fun t : ℝ => (1 : ℂ) + ↑t⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).add
      ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero)
  have hb := (hc.tendsto.comp hl).norm.eventually_le_const (lt_add_one ‖H 1‖)
  refine IsBigO.of_bound (Real.exp 1 * (‖H 1‖ + 1)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hb] with t ht hH
  let r := 1 + t⁻¹
  have hr : 1 < r := lt_add_of_pos_right _ (inv_pos.mpr ht)
  have h := rankin_bound (hρ.le.trans (le_mul_of_one_le_right hρ.le hr.le))
    (hconv ((ρ * r : ℝ) : ℂ) (by simpa using (show ρ < ρ * r by nlinarith))) ⌊Real.exp (t / ρ)⌋₊
  rw [norm_sum_terms ha, Complex.ofReal_mul, hF (r : ℂ) hr] at h
  have hr' : (r : ℂ) - 1 = (t⁻¹ : ℝ) := by simp [r]
  have hnorm : ‖((t⁻¹ : ℝ) : ℂ) ^ (β : ℂ)‖ = (t ^ β)⁻¹ := by
    rw [← Complex.ofReal_cpow (inv_nonneg.mpr ht.le), Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr ht.le) _), Real.inv_rpow ht.le]
  rw [hr', norm_div, hnorm, div_inv_eq_mul] at h
  have hex : Real.exp (-t) * (Real.exp (t / ρ)) ^ (ρ * r) = Real.exp 1 := by
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1
    dsimp [r]
    field_simp [hρ]
    ring
  have hb' : ‖H (r : ℂ)‖ ≤ ‖H 1‖ + 1 := by simpa [r] using hH
  rw [summatoryProfile, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  calc _ ≤ Real.exp (-t) * ((‖H (r : ℂ)‖ * t ^ β) * (Real.exp (t / ρ)) ^ (ρ * r)) := by
         gcongr
         exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
           (Nat.floor_le (Real.exp_pos _).le) (hρ.le.trans (le_mul_of_one_le_right hρ.le hr.le)))
           (by positivity))
    _ = Real.exp 1 * ‖H (r : ℂ)‖ * t ^ β := by rw [← hex]; ring
    _ ≤ _ := by gcongr

private lemma transformed_remainder {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → ℝ} {β : ℝ} {H : ℂ → ℂ}
    (hconv : ∀ s : ℂ, ρ < s.re → LSeriesSummable (fun n => (a n : ℂ)) s)
    (ha : ∀ n, 0 ≤ a n) (hcH : ContinuousAt H 1)
    (hF : ∀ s : ℂ, 1 < s.re → LSeries (fun n => (a n : ℂ)) ((ρ : ℂ) * s) = H s / (s - 1) ^ (β : ℂ))
    {z : ℂ} (hz : 0 < z.re) :
    HasLaplace (summatoryProfile ρ a - modelProfile (shiftedNumerator H) β) z
      (remainderQuotient (shiftedNumerator H) ⌈β⌉₊ z * z ^ ((⌈β⌉₊ : ℂ) - β)) := by
  let G := shiftedNumerator H
  have hs : 1 < (1 + z).re := by simpa
  have hz₀ : z ≠ 0 := fun h => by simp [h] at hz
  have hs₀ : 1 + z ≠ 0 := fun h => by norm_num [h] at hs
  have hp : z ^ (β : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz₀)
  have he := lseries_eq_mul_laplace hρ hconv hz
  rw [hF (1 + z) hs, add_sub_cancel_left] at he
  have hg : laplace (summatoryProfile ρ a) z = G z / z ^ (β : ℂ) := by
    dsimp [G, shiftedNumerator]
    field_simp [hs₀, hp] at he ⊢
    linear_combination -he
  have hc : LaplaceConvergent (summatoryProfile ρ a) z := by
    apply laplaceConvergent_of_isBigO_exp _ (z.re / 2) (summatory_locallyIntegrable hρ ha) _
      (half_lt_self hz)
    exact (profile_polynomial_growth hρ ha hcH hconv hF).trans
      (isLittleO_rpow_exp_pos_mul_atTop β (half_pos hz)).isBigO
  have hm := hasLaplace_model G β hz
  have h := hasLaplace_sub hc hm.1
  rwa [hg, hm.2, singular_expansion G ⌈β⌉₊ β hz₀, add_sub_cancel_left] at h

/-! ### From Laplace transforms to frequency windows -/

private lemma damped_window {f : ℝ → ℂ} {x : ℝ} (hf : LaplaceConvergent f x)
    {k : ℝ → ℂ} (hk : Integrable k) (u : ℝ) :
    (∫ t in Ioi (0 : ℝ), (Complex.exp (-(x : ℂ) * t) * f t) *
      (∫ y : ℝ, k y * Complex.exp (((u - t : ℝ) : ℂ) * Complex.I * y))) =
      ∫ y : ℝ, (k y * Complex.exp ((u : ℂ) * Complex.I * y)) *
        laplace f ((x : ℂ) + y * Complex.I) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let d (t : ℝ) := Complex.exp (-(x : ℂ) * t) * f t
  let e (t y : ℝ) := Complex.exp (((u - t : ℝ) : ℂ) * Complex.I * y)
  have hd : Integrable d μ := hf
  have hφ : Continuous (fun p : ℝ × ℝ => e p.1 p.2) := by dsimp [e]; fun_prop
  have hφn (t y : ℝ) : ‖e t y‖ = 1 := by simp [e, Complex.norm_exp, Complex.mul_re]
  have hI : Integrable (fun p : ℝ × ℝ => e p.1 p.2 * (d p.1 * k p.2)) (μ.prod volume) :=
    (hd.mul_prod hk).bdd_mul hφ.aestronglyMeasurable (ae_of_all _ fun p => (hφn _ _).le)
  have hs := integral_integral_swap (f := fun t y => e t y * (d t * k y)) hI
  calc _ = ∫ t, ∫ y, e t y * (d t * k y) ∂volume ∂μ := by
          apply integral_congr_ae
          filter_upwards with t
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with y
          change d t * (k y * e t y) = _
          ring
    _ = _ := hs.trans (integral_congr_ae (ae_of_all _ fun y => by
          rw [laplace, ← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with t
          have hphase : e t y * Complex.exp (-(x : ℂ) * t) =
              Complex.exp ((u : ℂ) * Complex.I * y) *
              Complex.exp (-((x : ℂ) + y * Complex.I) * t) := by
            dsimp only [e]
            rw [← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_sub]
            congr 1
            ring
          dsimp only [d]
          simp only [smul_eq_mul]
          linear_combination (k y * f t) * hphase))

private lemma shifted_regular {H : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUre : {s : ℂ | 1 ≤ s.re} ⊆ U) (hH : DifferentiableOn ℂ H U) :
    ∃ V : Set ℂ, IsOpen V ∧ {z : ℂ | 0 ≤ z.re} ⊆ V ∧ DifferentiableOn ℂ (shiftedNumerator H) V := by
  let v (z : ℂ) := 1 + z
  let V := v ⁻¹' U ∩ {z | v z ≠ 0}
  have hd : Differentiable ℂ v := by dsimp [v]; fun_prop
  refine ⟨V, (hU.preimage hd.continuous).inter (isOpen_ne_fun hd.continuous continuous_const), ?_,
    ?_⟩
  · intro z hz
    have h : 1 ≤ (v z).re := by simpa [v] using hz
    refine ⟨hUre h, fun h0 => ?_⟩
    norm_num [h0] at h
  · have hmap : MapsTo v V U := fun _ h => h.1
    exact (hH.comp hd.differentiableOn hmap).div hd.differentiableOn (fun _ h => h.2)

private lemma horizontal_window_limit {a b : ℝ} (hab : a ≤ b) {k : ℝ → ℂ}
    (hk : ContinuousOn k (Icc a b)) {D : ℂ → ℂ} (hD : ContinuousOn D {z | 0 ≤ z.re}) :
    Tendsto (fun x : ℝ => ∫ y in a..b, k y * D ((x : ℂ) + y * Complex.I))
      (𝓝[>] 0) (𝓝 (∫ y in a..b, k y * D (y * Complex.I))) := by
  let P := Icc (0 : ℝ) 1 ×ˢ Icc a b
  let W (p : ℝ × ℝ) := k p.2 * D ((p.1 : ℂ) + p.2 * Complex.I)
  have hw : ContinuousOn W P := by
    have hmap : MapsTo Prod.snd P (Icc a b) := fun _ hp => hp.2
    apply (hk.comp continuous_snd.continuousOn hmap).mul
    apply hD.comp (by fun_prop)
    intro p hp
    change 0 ≤ ((p.1 : ℂ) + p.2 * Complex.I).re
    simpa using hp.1.1
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hw
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    rw [uIoc_of_le hab]
    have hc : ContinuousOn (fun y : ℝ => W (x, y)) (Icc a b) :=
      hw.comp (by fun_prop) (fun _ hy => ⟨⟨hx.1.le, hx.2.le⟩, hy⟩)
    exact (hc.intervalIntegrable_of_Icc hab).1.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    refine ae_of_all _ fun y hy => ?_
    rw [uIoc_of_le hab] at hy
    exact hC (x, y) ⟨⟨hx.1.le, hx.2.le⟩, ⟨hy.1.le, hy.2⟩⟩
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun y hy => tendsto_const_nhds.mul ?_
    have h₀ : (y : ℂ) * Complex.I ∈ {z : ℂ | 0 ≤ z.re} := by simp
    apply (hD _ h₀).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Tendsto (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) (𝓝 0) _ :=
        (Complex.continuous_ofReal.tendsto 0).add_const ((y : ℂ) * Complex.I)
      simpa using h.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using (show 0 < x from hx).le

private lemma physical_window_limit {f K : ℝ → ℂ} (u : ℝ)
    (hi : IntegrableOn (fun t => f t * K (u - t)) (Ioi 0)) :
    Tendsto (fun x : ℝ => ∫ t in Ioi (0 : ℝ), (Complex.exp (-(x : ℂ) * t) * f t) * K (u - t))
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), f t * K (u - t))) := by
  simp_rw [mul_assoc]
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t * K (u - t)‖)
  · filter_upwards with x
    have hc : Continuous (fun t : ℝ => Complex.exp (-(x : ℂ) * t)) := by fun_prop
    exact hc.aestronglyMeasurable.mul hi.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0 < x from hx).le) ht.le
  · exact hi.norm
  · filter_upwards with t
    have hc : Continuous (fun x : ℝ => Complex.exp (-(x : ℂ) * t) * (f t * K (u - t))) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

private lemma smoothed_remainder_identity {a b : ℝ} (hab : a ≤ b) {k : ℝ → ℂ}
    (hk : Continuous k) (hs : ∀ y ∉ Ioc a b, k y = 0) {f : ℝ → ℂ} {D : ℂ → ℂ}
    (hD : ContinuousOn D {z | 0 ≤ z.re}) (hL : ∀ z : ℂ, 0 < z.re → HasLaplace f z (D z))
    (u : ℝ) (K : ℝ → ℂ) (hK : ∀ v : ℝ, K v = ∫ y : ℝ, k y * Complex.exp ((v : ℂ) * Complex.I * y))
    (hi : IntegrableOn (fun t => f t * K (u - t)) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), f t * K (u - t)) =
      ∫ y in a..b, (k y * Complex.exp ((u : ℂ) * Complex.I * y)) * D (y * Complex.I) := by
  have hsc : HasCompactSupport k := HasCompactSupport.intro isCompact_Icc fun y hy =>
    hs y (fun h => hy ⟨h.1.le, h.2⟩)
  have hp := physical_window_limit u hi
  have hs' := horizontal_window_limit hab (hk.mul (show Continuous
    (fun y : ℝ => Complex.exp ((u : ℂ) * Complex.I * y)) by fun_prop)).continuousOn hD
  apply tendsto_nhds_unique_of_eventuallyEq hp hs'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h := damped_window (hL (x : ℂ) hx).1 (hk.integrable_of_hasCompactSupport hsc) u
  simp_rw [← hK] at h
  rw [h, intervalIntegral.integral_of_le hab]
  symm
  trans ∫ y : ℝ, (k y * Complex.exp ((u : ℂ) * Complex.I * y)) * D ((x : ℂ) + y * Complex.I)
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    simp [hs y hy]
  · apply integral_congr_ae
    filter_upwards with y
    rw [(hL _ (by simpa using (show 0 < x from hx) : 0 < ((x : ℂ) + y * Complex.I).re)).2]

private lemma cusp_window_bound {T γ : ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ)
    {q : ℝ → ℂ} (hq : ContDiff ℝ 1 q) :
    (fun u : ℝ => ∫ y in (-T)..T, q y * ((y : ℂ) * Complex.I) ^ (γ : ℂ) *
      Complex.exp ((u : ℂ) * Complex.I * y)) =O[atTop] fun u : ℝ => u⁻¹ := by
  let F (u y : ℝ) := q y * ((y : ℂ) * Complex.I) ^ (γ : ℂ) *
      Complex.exp ((u : ℂ) * Complex.I * y)
  have haxis : Continuous (fun y : ℝ => ((y : ℂ) * Complex.I) ^ (γ : ℂ)) := by
    rcases hγ.eq_or_lt with h | h
    · subst γ; simp [continuous_const]
    · refine continuous_iff_continuousAt.mpr fun y => ?_
      apply (Complex.continuousAt_cpow_const_of_re_pos (Or.inl ?_)
        (show 0 < (γ : ℂ).re from h)).comp
        (show ContinuousAt (fun t : ℝ => (t : ℂ) * Complex.I) y by fun_prop)
      simp
  have hc (u : ℝ) : Continuous (F u) := (hq.continuous.mul haxis).mul (by fun_prop)
  have hray (d : ℝ) (hd : ‖d‖ = 1) :
      (fun u : ℝ => ∫ t in (0 : ℝ)..T, F u (d * t)) =O[atTop] fun u : ℝ => u⁻¹ := by
    let Q (t : ℝ) := q (d * t) * (((d : ℂ) * Complex.I) ^ (γ : ℂ))
    have hQ : ContDiff ℝ 1 Q := (hq.comp (contDiff_const.mul contDiff_id)).mul contDiff_const
    have hr := boundary_ray_decay hT hγ hQ.continuous.continuousOn
      (hQ.continuous_deriv le_rfl).continuousOn
      (fun t _ => (hQ.differentiable one_ne_zero t).hasDerivAt) hd
    apply hr.congr_left
    intro u
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    have hs : ((t : ℂ) * ((d : ℂ) * Complex.I)) ^ (γ : ℂ) =
        (t ^ γ : ℝ) * (((d : ℂ) * Complex.I) ^ (γ : ℂ)) := by
      rw [Complex.mul_cpow _ (γ : ℂ), ← Complex.ofReal_cpow ht.1]
      simp only [Complex.arg_ofReal_of_nonneg ht.1, zero_add]
      exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    dsimp only [F, Q]
    rw [Complex.ofReal_mul, show (d : ℂ) * t * Complex.I = t * ((d : ℂ) * Complex.I) by ring, hs,
      show (u : ℂ) * Complex.I * (d * t) = u * d * Complex.I * t by ring]
    ring
  have hp := hray 1 (by simp)
  have hm := hray (-1) (by simp)
  simp only [one_mul] at hp
  simp only [neg_one_mul] at hm
  apply (hm.add hp).congr_left
  intro u
  have hneg := intervalIntegral.integral_comp_neg (F u) (a := (0 : ℝ)) (b := T)
  simp only [neg_zero] at hneg
  change (∫ t in (0 : ℝ)..T, F u (-t)) + (∫ t in (0 : ℝ)..T, F u t) = _
  rw [hneg, intervalIntegral.integral_add_adjacent_intervals ((hc u).intervalIntegrable _ _)
    ((hc u).intervalIntegrable _ _)]

private lemma smoothed_profile_error {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hconv : ∀ s : ℂ, ρ < s.re → LSeriesSummable (fun n => (a n : ℂ)) s)
    {H : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hUre : {s : ℂ | 1 ≤ s.re} ⊆ U)
    (hH : DifferentiableOn ℂ H U) (ha : ∀ n, 0 ≤ a n) (hcH : ContinuousAt H 1)
    (hF : ∀ s : ℂ, 1 < s.re → LSeries (fun n => (a n : ℂ)) ((ρ : ℂ) * s) = H s / (s - 1) ^ (β : ℂ))
    {T : ℝ} (hT : 0 ≤ T) {k : ℝ → ℂ} (hk : ContDiff ℝ 1 k) (hs : ∀ y ∉ Ioc (-T) T, k y = 0)
    {K : ℝ → ℂ} (hK : ∀ v : ℝ, K v = ∫ y : ℝ, k y * Complex.exp ((v : ℂ) * Complex.I * y))
    (hi : ∀ u : ℝ, IntegrableOn (fun t =>
      (summatoryProfile ρ a - modelProfile (shiftedNumerator H) β) t * K (u - t)) (Ioi 0)) :
    (fun u : ℝ => ∫ t in Ioi (0 : ℝ),
      (summatoryProfile ρ a - modelProfile (shiftedNumerator H) β) t *
      K (u - t)) =o[atTop] (fun u : ℝ => u ^ (β - 1)) := by
  let G := shiftedNumerator H
  let n := ⌈β⌉₊
  let γ := (n : ℝ) - β
  let Q := remainderQuotient G n
  have hγ : 0 ≤ γ := sub_nonneg.mpr (Nat.le_ceil β)
  obtain ⟨V, hV, hV₀, hG⟩ := shifted_regular hU hUre hH
  have hQ : DifferentiableOn ℂ Q V := differentiableOn_remainderQuotient
    (hV.mem_nhds (hV₀ (by simp))) hG n
  have hcont : ContDiff ℝ 1 (fun y : ℝ => Q ((y : ℂ) * Complex.I)) := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    have hA := hQ.analyticOnNhd hV _ (hV₀ (show 0 ≤ ((y : ℂ) * Complex.I).re by simp))
    exact ((hA.restrictScalars (𝕜 := ℝ)).contDiffAt).comp y
      ((Complex.ofRealCLM.contDiff.mul contDiff_const).contDiffAt)
  have hD := boundary_remainder_continuous hV hV₀ hG (Nat.le_ceil β)
  have h := (cusp_window_bound hT hγ (hk.mul hcont)).trans_isLittleO (inv_littleO_main_scale hβ)
  apply h.congr_left
  intro u
  have he := smoothed_remainder_identity (neg_le_self hT) hk.continuous hs hD
    (fun z hz => transformed_remainder hρ hconv ha hcH hF hz) u K hK (hi u)
  rw [he]
  apply intervalIntegral.integral_congr
  intro y _
  simp only [Q, G, γ, n, Complex.ofReal_sub, Complex.ofReal_natCast]
  ring

private lemma rpow_ratio_bound {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (p : ℝ) :
    s ^ p / t ^ p ≤ (1 + |t - s|) ^ |p| := by
  have hs₀ := zero_lt_one.trans_le hs
  have ht₀ := zero_lt_one.trans_le ht
  have hdiv {v w : ℝ} (hw : 1 ≤ w) : v / w ≤ 1 + |w - v| := by
    rw [div_le_iff₀ (zero_lt_one.trans_le hw)]
    nlinarith [neg_le_abs (w - v), mul_nonneg (abs_nonneg (w - v)) (sub_nonneg.mpr hw)]
  rcases le_total 0 p with h | h
  · rw [← Real.div_rpow hs₀.le ht₀.le, abs_of_nonneg h]
    exact Real.rpow_le_rpow (div_nonneg hs₀.le ht₀.le) (hdiv ht) h
  · rw [abs_of_nonpos h, ← neg_neg p, Real.rpow_neg hs₀.le, Real.rpow_neg ht₀.le, inv_div_inv,
      ← Real.div_rpow ht₀.le hs₀.le]
    simp only [neg_neg]
    exact Real.rpow_le_rpow (div_nonneg ht₀.le hs₀.le)
      ((hdiv (v := t) hs).trans_eq (by rw [abs_sub_comm]))
      (neg_nonneg.mpr h)

private lemma truncated_power_window (p : ℝ) (K : ℝ → ℂ) (hm : Measurable K)
    (hi : Integrable (fun y : ℝ => (1 + |y|) ^ |p| * ‖K y‖)) :
    Tendsto (fun u : ℝ => ∫ y : ℝ, if 1 ≤ u - y then (((u - y) ^ p / u ^ p : ℝ) : ℂ) * K y else 0)
      atTop (𝓝 (∫ y, K y)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun y : ℝ => (1 + |y|) ^ |p| * ‖K y‖)
  · filter_upwards with u
    apply Measurable.aestronglyMeasurable
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      (by fun_prop) measurable_const
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    refine ae_of_all _ fun y => ?_
    split_ifs with hy
    · have hv : 0 ≤ (u - y) ^ p / u ^ p := div_nonneg
        (Real.rpow_nonneg (zero_le_one.trans hy) _) (Real.rpow_nonneg (zero_le_one.trans hu) _)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa using rpow_ratio_bound hy hu p
    · rw [norm_zero]
      positivity
  · exact hi
  · refine ae_of_all _ fun y => ?_
    have h₁ : Tendsto (fun u : ℝ => (u - y) / u) atTop (𝓝 1) := by
      have h₂ : Tendsto (fun u : ℝ => y * u⁻¹) atTop (𝓝 (y * 0)) :=
        tendsto_const_nhds.mul tendsto_inv_atTop_zero
      have h₃ := tendsto_const_nhds (x := (1 : ℝ)) |>.sub h₂
      simp only [mul_zero, sub_zero] at h₃
      refine h₃.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [sub_div, div_self hu.ne', div_eq_mul_inv]
    have h₂ : Tendsto (fun u : ℝ => ((u - y) / u) ^ p) atTop (𝓝 1) := by
      have h := (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := p)
        (Or.inl one_ne_zero)).continuousAt.tendsto.comp h₁
      simpa only [Function.comp_def, Real.one_rpow] using h
    have h₃ := ((Complex.continuous_ofReal.tendsto 1).comp h₂).mul_const (K y)
    rw [Complex.ofReal_one, one_mul] at h₃
    refine h₃.congr' ?_
    filter_upwards [eventually_ge_atTop (1 + |y|)] with u hu
    have h : 1 ≤ u - y := by linarith [le_abs_self y]
    simp only [Function.comp_apply, ite_eq_left h]
    rw [Real.div_rpow (zero_le_one.trans h) (show 0 ≤ u by linarith [abs_nonneg y])]

/-! ### Convolving the singular powers with Schwartz functions -/

private lemma window_moment (K : SchwartzMap ℝ ℂ) (p : ℝ) :
    Integrable (fun y : ℝ => (1 + |y|) ^ p * ‖K y‖) := by
  let n := ⌈p⌉₊
  have h := ((K.integrable (μ := volume)).norm.add
    (K.integrable_pow_mul volume n)).const_mul (2 ^ n : ℝ)
  apply h.mono' (Measurable.aestronglyMeasurable (by fun_prop))
  refine ae_of_all _ fun y => ?_
  have h₁ : (1 + |y|) ^ p ≤ (1 + |y|) ^ n := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ 1 + |y| by linarith [abs_nonneg y]) (Nat.le_ceil p)
  have h₂ : (1 + |y|) ^ n ≤ (2 : ℝ) ^ n * (1 + |y| ^ n) := by
    rcases le_total |y| 1 with hy | hy
    · calc _ ≤ (2 : ℝ) ^ n := by gcongr; linarith
           _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ (2 : ℝ) ^ n by positivity)
                                     (pow_nonneg (abs_nonneg y) n)]
    · calc _ ≤ (2 * |y|) ^ n := by gcongr; linarith
           _ ≤ _ := by rw [mul_pow]; gcongr; linarith
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1 + |y|) ^ p * ‖K y‖)]
  change _ ≤ 2 ^ n * (‖K y‖ + ‖y‖ ^ n * ‖K y‖)
  rw [Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (h₁.trans h₂) (norm_nonneg _)).trans_eq (by ring)

private lemma integrable_window {f : ℝ → ℂ} {p : ℝ}
    (hl : LocallyIntegrableOn f (Ici 0)) (hg : f =O[atTop] fun t : ℝ => t ^ p)
    (K : SchwartzMap ℝ ℂ) (u : ℝ) : IntegrableOn (fun t => f t * K (u - t)) (Ioi 0) := by
  let L := K.compSubConstCLM ℂ (-u)
  have hL (t : ℝ) : L (-t) = K (u - t) := by simp [L, sub_eq_add_neg, add_comm]
  have hw := (window_moment L |p|).comp_neg
  have hwi : Integrable (fun t : ℝ => (1 + |t|) ^ |p| * ‖K (u - t)‖) := by
    simpa only [Function.comp_def, abs_neg, hL] using hw
  have hc : Continuous (fun t : ℝ => K (u - t)) :=
    K.continuous.comp (continuous_const.sub continuous_id)
  have hlocal := hl.mul_continuousOn hc.continuousOn isClosed_Ici.isLocallyClosed
  refine IntegrableOn.mono_set (t := Ici 0) ?_ Ioi_subset_Ici_self
  apply hlocal.integrableOn_of_isBigO_atTop (g := fun t : ℝ => (1 + |t|) ^ |p| * ‖K (u - t)‖) _
    ⟨univ, univ_mem, hwi.integrableOn⟩
  obtain ⟨C, hCp, hC⟩ := hg.exists_pos
  refine IsBigO.of_bound C ?_
  filter_upwards [hC.bound, eventually_ge_atTop (1 : ℝ)] with t ht ht₁
  have hp : t ^ p ≤ (1 + |t|) ^ |p| :=
    (Real.rpow_le_rpow_of_exponent_le ht₁ (le_abs_self _)).trans
      (Real.rpow_le_rpow (zero_le_one.trans ht₁) (by linarith [le_abs_self t]) (abs_nonneg _))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ht₁) _)] at ht
  simp only [norm_mul, norm_norm, Real.norm_of_nonneg (by positivity : 0 ≤ (1 + |t|) ^ |p|)]
  calc _ ≤ (C * (1 + |t|) ^ |p|) * ‖K (u - t)‖ := by gcongr; exact ht.trans (by gcongr)
       _ = _ := by ring

private lemma power_window_integrable {s : ℝ} (hs : 0 < s) (K : SchwartzMap ℝ ℂ) (u : ℝ) :
    IntegrableOn (fun t => powerProfile s t * K (u - t)) (Ioi 0) := by
  apply integrable_window (p := s - 1) (powerProfile_locallyIntegrable hs)
  simpa only [isBigO_iff, powerProfile, Complex.norm_real] using
    (isBigO_refl (fun t : ℝ => t ^ (s - 1)) atTop)

-- The interval near zero needs a separate estimate when the power has a singularity there.
private lemma small_power_window {p : ℝ} (hp : -1 < p) (K : SchwartzMap ℝ ℂ) :
    (fun u : ℝ => ∫ t in Ioo (0 : ℝ) 1, ((t ^ p : ℝ) : ℂ) * K (u - t))
      =O[atTop] fun u : ℝ => u⁻¹ := by
  let M := SchwartzMap.seminorm ℝ 1 0 K
  have hi : IntegrableOn (fun t : ℝ => t ^ p) (Ioo 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hp).1.mono_set Ioo_subset_Ioc_self
  refine IsBigO.of_bound ((∫ t in Ioo (0 : ℝ) 1, t ^ p) * (2 * M)) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
  have hu₀ : 0 < u := by linarith
  have hbound {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ‖K (u - t)‖ ≤ (2 * M) * u⁻¹ := by
    have h := K.norm_pow_mul_le_seminorm ℝ 1 (u - t)
    rw [pow_one, Real.norm_of_nonneg (by linarith [ht.2] : 0 ≤ u - t)] at h
    rw [← div_eq_mul_inv, le_div_iff₀ hu₀]
    nlinarith [mul_nonneg (show 0 ≤ u - 2 * t by linarith [ht.2]) (norm_nonneg (K (u - t)))]
  calc _ ≤ ∫ t in Ioo (0 : ℝ) 1, (t ^ p) * ((2 * M) * u⁻¹) := by
            apply norm_integral_le_of_norm_le (hi.mul_const _)
            filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
            exact mul_le_mul_of_nonneg_left (hbound ht) (Real.rpow_nonneg ht.1.le _)
       _ = _ := by rw [integral_mul_const, Real.norm_of_nonneg (inv_nonneg.mpr hu₀.le)]; ring

private lemma window_div_tendsto {f : ℝ → ℂ} {p : ℝ}
    (h : f =o[atTop] fun u : ℝ => u ^ p) :
    Tendsto (fun u : ℝ => f u / (u ^ p : ℝ)) atTop (𝓝 0) := by
  have h' : f =o[atTop] (fun u : ℝ => ((u ^ p : ℝ) : ℂ)) := by
    simpa only [isLittleO_iff, Complex.norm_real] using h
  apply (isLittleO_iff_tendsto' _).mp h'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact fun he => False.elim ((Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu p).ne') he)

private lemma power_window_limit {s : ℝ} (hs : 0 < s) (K : SchwartzMap ℝ ℂ) :
    Tendsto (fun u : ℝ => (∫ t in Ioi (0 : ℝ), powerProfile s t * K (u - t)) /
      (u ^ (s - 1) : ℝ)) atTop (𝓝 (∫ y, K y)) := by
  let p := s - 1
  have hsmall := window_div_tendsto ((small_power_window (p := p)
    (by dsimp [p]; linarith) K).trans_isLittleO
    (inv_littleO_main_scale hs))
  have hlarge := truncated_power_window p K K.continuous.measurable (window_moment K |p|)
  have h := hsmall.add hlarge
  rw [zero_add] at h
  refine h.congr (fun u => ?_)
  let F (t : ℝ) := powerProfile s t * K (u - t)
  have hI : IntegrableOn F (Ioi 0) := power_window_integrable hs K u
  have hun : Ioo (0 : ℝ) 1 ∪ Ici 1 = Ioi 0 := by
    ext t; simp only [mem_union, mem_Ioo, mem_Ici, mem_Ioi]; grind
  have hd : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) := disjoint_left.mpr fun _ ht h => ht.2.not_ge h
  have hsplit := setIntegral_union hd measurableSet_Ici
    (hI.mono_set fun _ h => h.1) (hI.mono_set fun _ h => zero_lt_one.trans_le h)
  rw [hun] at hsplit
  change _ = (∫ t in Ioi 0, F t) / (u ^ p : ℝ)
  rw [hsplit, add_div]
  congr 1
  let G (t : ℝ) := if 1 ≤ t then ((t ^ p / u ^ p : ℝ) : ℂ) * K (u - t) else 0
  calc _ = ∫ y : ℝ, G (u - y) := by simp [G]
       _ = _ := (integral_sub_left_eq_self G volume u).trans (by
          change (∫ t : ℝ,
            (Ici (1 : ℝ)).indicator (fun t => ((t ^ p / u ^ p : ℝ) : ℂ) * K (u - t)) t) = _
          rw [integral_indicator measurableSet_Ici, div_eq_mul_inv (∫ t in Ici 1, F t),
            ← integral_mul_const]
          apply setIntegral_congr_fun measurableSet_Ici
          intro t _
          simp only [F, powerProfile, p, Complex.ofReal_div]
          ring)

private noncomputable def windowValue (f : ℝ → ℂ) (K : SchwartzMap ℝ ℂ) (u : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), f t * K (u - t)

private lemma model_window (G : ℂ → ℂ) {β : ℝ} (K : SchwartzMap ℝ ℂ) (u : ℝ) :
    IntegrableOn (fun t => modelProfile G β t * K (u - t)) (Ioi 0) ∧
    windowValue (modelProfile G β) K u = ∑ j ∈ Finset.range ⌈β⌉₊,
      (remainderQuotient G j 0 / Complex.Gamma (β - j)) *
        windowValue (powerProfile (β - j)) K u := by
  let c (j : ℕ) := remainderQuotient G j 0 / Complex.Gamma (β - j)
  have hi {j : ℕ} (hj : j ∈ Finset.range ⌈β⌉₊) := (power_window_integrable
    (sub_pos.mpr (Nat.lt_ceil.mp (Finset.mem_range.mp hj))) K u).const_mul (c j)
  have he (t : ℝ) : modelProfile G β t * K (u - t) = ∑ j ∈ Finset.range ⌈β⌉₊,
      c j * (powerProfile (β - j) t * K (u - t)) := by
    simp only [modelProfile, Finset.sum_apply, Finset.sum_mul, c, mul_assoc]
  simp only [windowValue, he]
  exact ⟨integrable_finsetSum _ (fun _ hj => hi hj),
    (integral_finsetSum _ (fun _ hj => hi hj)).trans
    (by simp only [integral_const_mul, c])⟩

private lemma model_window_limit (G : ℂ → ℂ) {β : ℝ} (hβ : 0 < β) (K : SchwartzMap ℝ ℂ) :
    Tendsto (fun u : ℝ => windowValue (modelProfile G β) K u / (u ^ (β - 1) : ℝ)) atTop
      (𝓝 ((G 0 / Complex.Gamma β) * ∫ y, K y)) := by
  let c (j : ℕ) := remainderQuotient G j 0 / Complex.Gamma (β - j)
  let A (j : ℕ) (u : ℝ) := c j * windowValue (powerProfile (β - j)) K u / (u ^ (β - 1) : ℝ)
  have h (j : ℕ) (hj : j ∈ Finset.range ⌈β⌉₊) : Tendsto (A j) atTop
      (𝓝 (if j = 0 then (G 0 / Complex.Gamma β) * ∫ y, K y else 0)) := by
    have hp := power_window_limit (sub_pos.mpr (Nat.lt_ceil.mp (Finset.mem_range.mp hj))) K
    rcases eq_or_ne j 0 with rfl | hn
    · simpa [A, c, remainderQuotient, windowValue, mul_div_assoc] using hp.const_mul (c 0)
    rw [ite_eq_right hn]
    have hdec := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_rpow_neg_atTop
      (by exact_mod_cast Nat.pos_of_ne_zero hn : 0 < (j : ℝ)))
    have hz := (hp.const_mul (c j)).mul hdec
    rw [Complex.ofReal_zero, mul_zero] at hz
    refine hz.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have he : u ^ (β - (j : ℝ) - 1) = u ^ (β - 1) * u ^ (-(j : ℝ)) := by
      rw [← Real.rpow_add hu]; congr 1; ring
    simp only [Function.comp_apply, A, windowValue, he, Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu (β - 1)).ne',
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu (-(j : ℝ))).ne']
    exact mul_div_cancel_right₀ _
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu (-(j : ℝ))).ne')
  have h₀ : 0 ∈ Finset.range ⌈β⌉₊ := Finset.mem_range.mpr (Nat.ceil_pos.mpr hβ)
  have hl := tendsto_finsetSum _ h
  simp only [Finset.sum_ite_eq', h₀, ite_true] at hl
  exact hl.congr fun u => by rw [(model_window G K u).2, Finset.sum_div]

private lemma smooth_window_limit {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {β : ℝ} (hβ : 0 < β)
    (hconv : ∀ s : ℂ, ρ < s.re → LSeriesSummable (fun n => (a n : ℂ)) s)
    {H : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hUre : {s : ℂ | 1 ≤ s.re} ⊆ U)
    (hH : DifferentiableOn ℂ H U)
    (hF : ∀ s : ℂ, 1 < s.re → LSeries (fun n => (a n : ℂ)) ((ρ : ℂ) * s) = H s / (s - 1) ^ (β : ℂ))
    (K : SchwartzMap ℝ ℂ) {T : ℝ} (hT : 0 ≤ T) {k : ℝ → ℂ} (hk : ContDiff ℝ 1 k)
    (hs : ∀ y ∉ Ioc (-T) T, k y = 0)
    (hK : ∀ v : ℝ, K v = ∫ y : ℝ, k y * Complex.exp ((v : ℂ) * Complex.I * y)) :
    Tendsto (fun u : ℝ => windowValue (summatoryProfile ρ a) K u / (u ^ (β - 1) : ℝ)) atTop
      (𝓝 ((H 1 / Complex.Gamma β) * ∫ y, K y)) := by
  let G := shiftedNumerator H
  have hc := hH.continuousOn.continuousAt
    (hU.mem_nhds (hUre (by simp : (1 : ℂ) ∈ {s : ℂ | 1 ≤ s.re})))
  have hi := integrable_window (summatory_locallyIntegrable hρ ha)
    (profile_polynomial_growth hρ ha hc hconv hF) K
  have hd (u : ℝ) := (hi u).sub (model_window (β := β) G K u).1
  have he := smoothed_profile_error hρ hβ hconv hU hUre hH ha hc hF hT hk hs hK (fun u => by
    simp only [Pi.sub_apply, sub_mul]
    exact hd u)
  have hl := (window_div_tendsto he).add (model_window_limit G hβ K)
  simp only [zero_add, G, shiftedNumerator, add_zero, div_one] at hl
  apply hl.congr
  intro u
  simp only [Pi.sub_apply, sub_mul, windowValue]
  rw [integral_sub (hi u) (model_window (β := β) (shiftedNumerator H) K u).1, sub_div,
    sub_add_cancel]

/-! ### Compact spectra for a positive window and its second moment -/

open scoped FourierTransform ComplexConjugate

private def HasSpectrum (W : ℝ → ℝ) : Prop := ∃ k : SchwartzMap ℝ ℂ,
  HasCompactSupport (k : ℝ → ℂ) ∧ ∀ x, 𝓕 k x = (W x : ℂ)

private lemma fourier_deriv_window (k : SchwartzMap ℝ ℂ) (x : ℝ) :
    𝓕 (SchwartzMap.derivCLM ℂ ℂ k) x = (2 * Real.pi * Complex.I * x) * 𝓕 k x :=
  congrFun (Real.fourier_deriv k.integrable k.differentiable
    (SchwartzMap.derivCLM ℂ ℂ k).integrable) x

private lemma moment_spectrum {W : ℝ → ℝ} (h : HasSpectrum W) :
    HasSpectrum (fun x => x ^ 2 * W x) := by
  obtain ⟨k, hk, hW⟩ := h
  let D := SchwartzMap.derivCLM ℂ ℂ
  let c : ℂ := (2 * Real.pi * Complex.I)⁻¹ ^ 2
  refine ⟨c • D (D k), ?_, ?_⟩
  · exact (hk.deriv.deriv).smul_left
  · intro x
    simp only [FourierTransform.fourier_smul, smul_apply, smul_eq_mul, D,
      fourier_deriv_window, hW, Complex.ofReal_mul, Complex.ofReal_pow, c]
    have hz : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp [hz]

set_option maxHeartbeats 1000000 in
-- Elaboration unfolds the Schwartz convolution, two Fourier transforms, and their coercions.
private lemma positive_window : ∃ W : ℝ → ℝ, (∀ x, 0 ≤ W x) ∧ 0 < ∫ x, W x ∧ HasSpectrum W := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let χ : SchwartzMap ℝ ℂ := (b.hasCompactSupport.comp_left (g := Complex.ofRealCLM)
    (by simp)).toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hc : HasCompactSupport (χ : ℝ → ℂ) :=
    b.hasCompactSupport.comp_left (g := Complex.ofRealCLM) (by simp)
  have hχ (x : ℝ) : χ x = (b x : ℂ) := rfl
  have hsψ : HasCompactSupport (fun x : ℝ => χ (-x)) := hc.comp_homeomorph (Homeomorph.neg ℝ)
  let ψ : SchwartzMap ℝ ℂ := hsψ.toSchwartzMap ((χ.smooth _).comp contDiff_neg)
  have hψ (x : ℝ) : ψ x = (b (-x) : ℂ) := rfl
  have hcψ : HasCompactSupport (ψ : ℝ → ℂ) := hsψ
  let k := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) χ ψ
  have hk : HasCompactSupport (k : ℝ → ℂ) := by
    have he : (k : ℝ → ℂ) = MeasureTheory.convolution χ ψ (.mul ℂ ℂ) volume :=
      funext (SchwartzMap.convolution_apply _ χ ψ)
    rw [he]
    exact hc.convolution _ hcψ
  let W (x : ℝ) := ‖𝓕 χ x‖ ^ 2
  have hW (x : ℝ) : 𝓕 k x = (W x : ℂ) := by
    have hconj : 𝓕 ψ x = conj (𝓕 χ x) := by
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_real_eq,
        Real.fourier_real_eq, ← integral_conj]
      let F (y : ℝ) := conj (Real.fourierChar (-(y * x)) • χ y)
      trans ∫ y : ℝ, F (-y)
      · apply integral_congr_ae
        filter_upwards with y
        have htwo : conj (2 : ℂ) = 2 := by
          rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
        simp [F, hψ, hχ, Circle.smul_def, Real.fourierChar_apply, ← Complex.exp_conj, htwo]
      · exact integral_neg_eq_self F volume
    change 𝓕 k x = ((‖𝓕 χ x‖ ^ 2 : ℝ) : ℂ)
    rw [show k = _ from (rfl : k = SchwartzMap.convolution _ χ ψ), SchwartzMap.fourier_convolution,
      SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply', hconj, Complex.mul_conj,
      Complex.sq_norm]
  refine ⟨W, fun _ => sq_nonneg _, ?_, ⟨k, hk, hW⟩⟩
  have hi : Integrable W := by
    have h := ((𝓕 k).integrable (μ := volume)).re
    simpa only [hW, RCLike.re_to_complex, Complex.ofReal_re] using h
  have hne : ∃ x, 𝓕 χ x ≠ 0 := by
    by_contra! h
    have hz : 𝓕 χ = 0 := by ext x : 1; exact h x
    have hx : χ = 0 :=
      (FourierTransform.fourierCLE ℂ (SchwartzMap ℝ ℂ)).injective (by simpa using hz)
    have h0 : (b 0 : ℂ) = 0 := congrArg (fun f : SchwartzMap ℝ ℂ => f 0) hx
    rw [b.one_of_mem_closedBall (by simp [b])] at h0
    exact one_ne_zero h0
  obtain ⟨x, hx⟩ := hne
  exact integral_pos_of_integrable_nonneg_ne_zero (x := x) ((𝓕 χ).continuous.norm.pow 2) hi
    (fun _ => sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))

private lemma dilation_data {W : ℝ → ℝ} (hW : HasSpectrum W) {h : ℝ} (hh : 0 < h) :
    ∃ (K : SchwartzMap ℝ ℂ) (T : ℝ) (f : ℝ → ℂ), 0 ≤ T ∧ ContDiff ℝ 1 f ∧
      (∀ y ∉ Ioc (-T) T, f y = 0) ∧ (∀ v : ℝ, K v = ∫ y : ℝ,
        f y * Complex.exp ((v : ℂ) * Complex.I * y)) ∧
      ∀ v, K v = (W (v / h) : ℂ) := by
  obtain ⟨k, hk, hW⟩ := hW
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 h⁻¹ (inv_ne_zero hh.ne'))
  let K := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (𝓕 k)
  have hK (v : ℝ) : K v = 𝓕 k (v / h) := by
    simp [K, e, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      ContinuousLinearEquiv.unitsEquivAut_apply, div_eq_mul_inv]
  let A := -h / (2 * Real.pi)
  have hA : A ≠ 0 := div_ne_zero (neg_ne_zero.mpr hh.ne') (by positivity)
  let f (y : ℝ) := ((|A| : ℝ) : ℂ) * k (A * y)
  have hd : ContDiff ℝ 1 f :=
    contDiff_const.mul ((k.smooth 1).comp (contDiff_const.mul contDiff_id))
  let e' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 A hA)
  have hc₀ : HasCompactSupport (fun y : ℝ => k (A * y)) := by
    simpa [e', Function.comp_def, ContinuousLinearEquiv.unitsEquivAut_apply,
      mul_comm A] using hk.comp_homeomorph e'.toHomeomorph
  have hc : HasCompactSupport f := hc₀.mul_left (f := fun _ => ((|A| : ℝ) : ℂ))
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  let T := |R| + 1
  refine ⟨K, T, f, by dsimp [T]; positivity, hd, ?_, ?_, fun v => (hK v).trans (hW _)⟩
  · intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h := Metric.mem_closedBall.mp (hR hmem)
    rw [dist_zero_right, Real.norm_eq_abs] at h
    exact hy ⟨by dsimp [T]; linarith [neg_le_abs y, le_abs_self R],
      by dsimp [T]; linarith [le_abs_self y, le_abs_self R]⟩
  · intro v
    let F (y : ℝ) := k y * Complex.exp ((v : ℂ) * Complex.I * (y / A : ℝ))
    have he (y : ℝ) : f y * Complex.exp ((v : ℂ) * Complex.I * y) =
        ((|A| : ℝ) : ℂ) * F (A * y) := by
      simp only [f, F, mul_div_cancel_left₀ _ hA, mul_assoc]
    rw [hK, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    simp_rw [he]
    rw [integral_const_mul, Measure.integral_comp_mul_left, Complex.real_smul,
      ← mul_assoc, abs_inv, Complex.ofReal_inv,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hA)), one_mul]
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [F, A]
    rw [smul_eq_mul, mul_comm (k y)]
    congr 2
    push_cast
    field_simp

private noncomputable def cutoffProfile (ρ : ℝ) (a : ℕ → ℝ) : ℝ → ℝ :=
  (Ioi 0).indicator (realProfile ρ a)

private lemma cutoff_nonneg {ρ : ℝ} {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (t : ℝ) :
    0 ≤ cutoffProfile ρ a t := by
  exact indicator_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ =>
    ha i)) _

private lemma cutoff_mono {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    Monotone (fun t => Real.exp t * cutoffProfile ρ a t) := by
  have he (t : ℝ) : Real.exp t * cutoffProfile ρ a t = (Ioi 0).indicator (realSum ρ a) t := by
    by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [cutoffProfile, ht, realProfile, ← mul_assoc,
      ← Real.exp_add]
  intro x y hxy
  change Real.exp x * cutoffProfile ρ a x ≤ Real.exp y * cutoffProfile ρ a y
  rw [he, he]
  by_cases hx : 0 < x
  · simp only [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx),
    indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hx.trans_le hxy)]
    exact realSum_mono hρ ha hxy
  · rw [indicator_of_notMem hx]
    exact indicator_nonneg (fun _ _ => Finset.sum_nonneg fun i _ => ha i) _

private noncomputable def sample (g W : ℝ → ℝ) (h u : ℝ) := ∫ y, g (u - h * y) * W y

private def WindowTest (g W : ℝ → ℝ) (p c : ℝ) : Prop := Integrable W ∧ ∀ h : ℝ, 0 < h →
  (∀ u : ℝ, Integrable (fun y => g (u - h * y) * W y)) ∧
    Tendsto (fun u => sample g W h u / u ^ p) atTop (𝓝 (c * ∫ y, W y))

private lemma sample_test {ρ : ℝ} {a : ℕ → ℝ} {p c : ℝ} {W : ℝ → ℝ} (hW : HasSpectrum W)
    (hi : ∀ (K : SchwartzMap ℝ ℂ) u,
      IntegrableOn (fun t => summatoryProfile ρ a t * K (u - t)) (Ioi 0))
    (hl : ∀ (K : SchwartzMap ℝ ℂ) {T : ℝ} {k : ℝ → ℂ}, 0 ≤ T → ContDiff ℝ 1 k →
      (∀ y ∉ Ioc (-T) T, k y = 0) → (∀ v : ℝ, K v = ∫ y : ℝ,
        k y * Complex.exp ((v : ℂ) * Complex.I * y)) →
      Tendsto (fun u : ℝ => windowValue (summatoryProfile ρ a) K u / (u ^ p : ℝ)) atTop
        (𝓝 ((c : ℂ) * ∫ y, K y))) : WindowTest (cutoffProfile ρ a) W p c := by
  obtain ⟨s, hcs, hs⟩ := hW
  have hWi : Integrable W := by
    have h := ((𝓕 s).integrable (μ := volume)).re
    simpa only [hs, RCLike.re_to_complex, Complex.ofReal_re] using h
  refine ⟨hWi, fun h hh => ?_⟩
  obtain ⟨K, T, k, hT, hk, hS, hF, hK⟩ := dilation_data ⟨s, hcs, hs⟩ hh
  let g := cutoffProfile ρ a
  have hfun (u t : ℝ) : (Ioi (0 : ℝ)).indicator (fun z => summatoryProfile ρ a z * K (u - z)) t =
      ((g t * W ((u - t) / h) : ℝ) : ℂ) := by
    by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [g, cutoffProfile, ht, summatory_eq_real, hK]
  have hI (u : ℝ) : Integrable (fun t : ℝ => g t * W ((u - t) / h)) := by
    have hh' := (integrable_indicator_iff measurableSet_Ioi).mpr (hi K u)
    simpa only [hfun, RCLike.re_to_complex, Complex.ofReal_re] using hh'.re
  have hgi (u : ℝ) : Integrable (fun y => g (u - h * y) * W y) := by
    have hpre := (integrable_comp_sub_left (μ := volume) _ u).mpr (hI u)
    simpa [hh.ne'] using hpre.comp_mul_left' hh.ne'
  have hm : (∫ y, K y) = ((h * ∫ y, W y : ℝ) : ℂ) := by
    simp_rw [hK, ← inv_mul_eq_div]
    rw [integral_complex_ofReal, Measure.integral_comp_mul_left, inv_inv, abs_of_pos hh,
      smul_eq_mul]
  have he (u : ℝ) : windowValue (summatoryProfile ρ a) K u = ((h * sample g W h u : ℝ) : ℂ) := by
    rw [windowValue, ← integral_indicator measurableSet_Ioi]
    simp_rw [hfun]
    rw [integral_complex_ofReal]
    congr 1
    let A (y : ℝ) := g (u - y) * W (y / h)
    have hr := integral_sub_left_eq_self A volume u
    have hd := Measure.integral_comp_mul_left A h
    simp only [A, sub_sub_cancel] at hr
    have : sample g W h u = ∫ y, A (h * y) := by simp [sample, A, hh.ne']
    rw [hr, this, hd, abs_inv, abs_of_pos hh, smul_eq_mul, mul_inv_cancel_left₀ hh.ne']
  have hc := (hl K hT hk hS hF).div_const (h : ℂ)
  simp only [he, hm, Complex.ofReal_mul] at hc
  have hc' := (Complex.continuous_re.tendsto _).comp hc
  refine ⟨hgi, ?_⟩
  convert hc' using 1
  · ext u
    change sample g W h u / u ^ p = (((h : ℂ) * (sample g W h u : ℝ) / (u ^ p : ℝ) / (h : ℂ))).re
    rw [mul_div_assoc, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hh.ne'),
      ← Complex.ofReal_div, Complex.ofReal_re]
  · congr 1
    rw [mul_left_comm, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hh.ne'),
      ← Complex.ofReal_mul, Complex.ofReal_re]

/-! ### Recovering the pointwise limit -/

-- Use width `d²` and centers `u ± d`. Outside `|d*y| ≤ 1` the signed window is nonpositive.
private lemma window_sandwich {g W : ℝ → ℝ} {p c : ℝ}
    (hg : ∀ u, 0 ≤ g u) (hm : Monotone (fun u => Real.exp u * g u))
    (hW : ∀ y, 0 ≤ W y) (hA : WindowTest g W p c) (hB : WindowTest g (fun y => y ^ 2 * W y) p c)
    {d : ℝ} (hd : 0 < d) (u : ℝ) :
    (∫ y, W y - d ^ 2 * (y ^ 2 * W y)) * g u ≤ Real.exp (2 * d) * sample g W (d ^ 2) (u + d) ∧
    sample g W (d ^ 2) (u - d) - d ^ 2 * sample g (fun y => y ^ 2 * W y) (d ^ 2) (u - d) ≤
      (Real.exp (2 * d) * g u) * ∫ y, W y := by
  let h := d ^ 2
  let V (y : ℝ) := y ^ 2 * W y
  let E := Real.exp (2 * d)
  have hV (y : ℝ) : 0 ≤ V y := mul_nonneg (sq_nonneg _) (hW y)
  have hJ (y : ℝ) : W y - h * V y ≤ W y := sub_le_self _ (mul_nonneg (sq_nonneg _) (hV _))
  have hneg {y : ℝ} (hy : ¬ |d * y| ≤ 1) : W y - h * V y ≤ 0 := by
    have hs : 1 ≤ (d * y) ^ 2 := by nlinarith [sq_abs (d * y), lt_of_not_ge hy]
    have := mul_le_mul_of_nonneg_right hs (hW y)
    dsimp only [h, V]
    nlinarith only [this]
  have hloc {s t : ℝ} (hst : s ≤ t) (ht : t - s ≤ 2 * d) : g s ≤ E * g t := by
    have e := mul_le_mul_of_nonneg_left (hm hst) (Real.exp_pos (-s)).le
    simp only [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (hg t))
  have hbounds {y : ℝ} (hy : |d * y| ≤ 1) : -d ≤ h * y ∧ h * y ≤ d := by
    have ⟨hl, hr⟩ := abs_le.mp hy
    constructor <;> dsimp [h] <;> nlinarith [mul_le_mul_of_nonneg_left hl hd.le,
      mul_le_mul_of_nonneg_left hr hd.le]
  have hAi := (hA.2 h (sq_pos_of_pos hd)).1
  have hBi := (hB.2 h (sq_pos_of_pos hd)).1
  constructor
  · have hu := integral_mono ((hA.1.sub (hB.1.const_mul h)).mul_const (g u))
      ((hAi (u + d)).const_mul E)
      (fun y => show (W y - h * V y) * g u ≤ E * (g (u + d - h * y) * W y) from by
        by_cases hy : |d * y| ≤ 1
        · obtain ⟨h1, h2⟩ := hbounds hy
          calc _ ≤ W y * g u := mul_le_mul_of_nonneg_right (hJ _) (hg _)
               _ ≤ W y * (E * g (u + d - h * y)) := mul_le_mul_of_nonneg_left (hloc (by linarith)
                 (by linarith)) (hW y)
               _ = _ := by ring
        · exact (mul_nonpos_of_nonpos_of_nonneg (hneg hy) (hg _)).trans
            (mul_nonneg (Real.exp_pos _).le (mul_nonneg (hg _) (hW _))))
    simpa only [integral_mul_const, integral_const_mul, Pi.sub_apply, sample, E, h, V] using hu
  · have hl := integral_mono ((hAi (u - d)).sub ((hBi (u - d)).const_mul h))
      (hA.1.const_mul (E * g u))
      (fun y => show g (u - d - h * y) * W y - h * (g (u - d - h * y) * V y) ≤ (E * g u) *
        W y from by
        rw [show g (u - d - h * y) * W y - h * (g (u - d - h * y) * V y) = (W y - h * V y) *
          g (u - d - h * y) by ring]
        by_cases hy : |d * y| ≤ 1
        · obtain ⟨h1, h2⟩ := hbounds hy
          calc _ ≤ W y * g (u - d - h * y) := mul_le_mul_of_nonneg_right (hJ _) (hg _)
               _ ≤ W y * (E * g u) := mul_le_mul_of_nonneg_left (hloc (by linarith) (by linarith))
                 (hW y)
               _ = _ := mul_comm _ _
        · exact (mul_nonpos_of_nonpos_of_nonneg (hneg hy) (hg _)).trans
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hg _)) (hW _)))
    simp only [Pi.sub_apply] at hl
    rw [integral_sub (hAi _) ((hBi _).const_mul h), integral_const_mul, integral_const_mul] at hl
    exact hl

private lemma shift_normalized_limit {f : ℝ → ℝ} {p c : ℝ} (s : ℝ)
    (hf : Tendsto (fun u : ℝ => f u / u ^ p) atTop (𝓝 c)) :
    Tendsto (fun u : ℝ => f (u + s) / u ^ p) atTop (𝓝 c) := by
  have ha : Tendsto (fun u : ℝ => 1 + s * u⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.const_mul s)
  have hb := ((Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := p)
    (Or.inl one_ne_zero)).continuousAt.tendsto.comp ha)
  have h := (hf.comp (tendsto_atTop_add_const_right atTop s tendsto_id)).mul hb
  simp only [Real.one_rpow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-s))] with u hu
  have h0 : 0 < u := (le_max_left _ _).trans_lt hu
  have hs : 0 < u + s := by linarith [le_max_right (0 : ℝ) (-s)]
  have he : 1 + s * u⁻¹ = (u + s) / u := by rw [add_div, div_self h0.ne', div_eq_mul_inv]
  simp only [Function.comp_apply, id_eq, he, Real.div_rpow hs.le h0.le]
  field_simp [(Real.rpow_pos_of_pos hs p).ne', (Real.rpow_pos_of_pos h0 p).ne']

private lemma unsmooth_windows {g W : ℝ → ℝ} {p c : ℝ}
    (hg : ∀ u, 0 ≤ g u) (hm : Monotone (fun u => Real.exp u * g u))
    (hW : ∀ y, 0 ≤ W y) (hM : 0 < ∫ y, W y)
    (hA : WindowTest g W p c) (hB : WindowTest g (fun y => y ^ 2 * W y) p c) :
    Tendsto (fun u : ℝ => g u / u ^ p) atTop (𝓝 c) := by
  let V (y : ℝ) := y ^ 2 * W y
  let M := ∫ y, W y
  let Q := ∫ y, V y
  let E (d : ℝ) := Real.exp (2 * d)
  let J (d : ℝ) := M - d ^ 2 * Q
  have hE : Continuous E := by dsimp [E]; fun_prop
  have hJ : Continuous J := by dsimp [J]; fun_prop
  have hE0 : E 0 = 1 := by simp [E]
  have hJ0 : J 0 = M := by simp [J]
  have hmass (d : ℝ) : (∫ y, W y - d ^ 2 * (y ^ 2 * W y)) = J d := by
    rw [integral_sub hA.1 (hB.1.const_mul _), integral_const_mul]
  have hδ : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have hc : ∀ᶠ d : ℝ in 𝓝 0, (E d * M) * l < c * M - d ^ 2 * (c * Q) := by
      apply (show Continuous (fun d : ℝ => E d * M * l) by fun_prop).continuousAt.eventually_lt
        (show Continuous (fun d : ℝ => c * M - d ^ 2 * (c * Q)) by fun_prop).continuousAt
      simpa [hE0, mul_comm M] using mul_lt_mul_of_pos_right hl hM
    obtain ⟨d, hd, hd'⟩ := (hδ.and (hc.filter_mono nhdsWithin_le_nhds)).exists
    have h1 := shift_normalized_limit (-d) (hA.2 (d ^ 2) (sq_pos_of_pos hd)).2
    have h2 := shift_normalized_limit (-d) (hB.2 (d ^ 2) (sq_pos_of_pos hd)).2
    have ht := (h1.sub (h2.const_mul (d ^ 2))).eventually_const_lt hd'
    filter_upwards [ht, eventually_gt_atTop (0 : ℝ)] with u hu hu₀
    have h := (window_sandwich hg hm hW hA hB hd u).2
    have hp := Real.rpow_pos_of_pos hu₀ p
    have hupper := div_le_div_of_nonneg_right h hp.le
    change E d * M * l < sample g W (d ^ 2) (u + -d) / u ^ p - d ^ 2 * (sample g V (d ^ 2)
      (u + -d) / u ^ p) at hu
    rw [← sub_eq_add_neg, ← mul_div_assoc, ← sub_div] at hu
    have h' : (E d * M) * l < (E d * M) * (g u / u ^ p) :=
      (hu.trans_le hupper).trans_eq (by dsimp [E, M]; ring)
    exact lt_of_mul_lt_mul_left h' (by dsimp [E, M]; positivity)
  · intro l hl
    have hc : ∀ᶠ d : ℝ in 𝓝 0, E d * (c * M) < J d * l := by
      apply (show Continuous (fun d : ℝ => E d * (c * M)) by fun_prop).continuousAt.eventually_lt
        (show Continuous (fun d : ℝ => J d * l) by fun_prop).continuousAt
      simpa [hE0, hJ0, mul_comm M] using mul_lt_mul_of_pos_right hl hM
    have hj := (hJ.tendsto 0).eventually_const_lt (show 0 < J 0 by exact hJ0.symm ▸ hM)
    obtain ⟨d, hd, hd', hjd⟩ := (hδ.and ((hc.and hj).filter_mono nhdsWithin_le_nhds)).exists
    have ht := ((shift_normalized_limit d (hA.2 (d ^ 2)
      (sq_pos_of_pos hd)).2).const_mul (E d)).eventually_lt_const hd'
    filter_upwards [ht, eventually_gt_atTop (0 : ℝ)] with u hu hu₀
    have h := (window_sandwich hg hm hW hA hB hd u).1
    rw [hmass] at h
    have h' := div_le_div_of_nonneg_right h (Real.rpow_nonneg hu₀.le p)
    change E d * (sample g W (d ^ 2) (u + d) / u ^ p) < J d * l at hu
    rw [← mul_div_assoc] at hu
    have hbound : J d * (g u / u ^ p) < J d * l := by
      rw [← mul_div_assoc]
      exact h'.trans_lt hu
    exact lt_of_mul_lt_mul_left hbound hjd.le

-- The substitution s ↦ r s moves the pole to one and divides its residue by r.
private lemma cumulative_limit {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {r A : ℝ} (hr : 0 < r)
    {G : ℂ → ℂ} (hM : MeinardusHypotheses a r A G) :
    Tendsto (fun x : ℝ => (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k) / x ^ r) atTop (𝓝 (A / r)) := by
  obtain ⟨d, hd, _, hL, ⟨R, hR, hG⟩, _⟩ := hM
  let U := {s : ℂ | 0 < s.re}
  let H (s : ℂ) := ((A / r : ℝ) : ℂ) + (s - 1) * R (r * s)
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUre : {s : ℂ | 1 ≤ s.re} ⊆ U := fun s hs => zero_lt_one.trans_le (show 1 ≤ s.re from hs)
  have hH : DifferentiableOn ℂ H U := by
    apply DifferentiableOn.add (differentiableOn_const _)
    refine (differentiableOn_id.sub (differentiableOn_const _)).mul
      (hR.comp (f := fun s => (r : ℂ) * s) (by fun_prop) ?_)
    intro s hs
    change -d ≤ ((r : ℂ) * s).re
    simpa using (neg_nonpos.mpr hd.le).trans (mul_nonneg hr.le (show 0 < s.re from hs).le)
  have hc := hH.continuousOn.continuousAt (hU.mem_nhds (show (1 : ℂ) ∈ U by simp [U]))
  have hconv := fun s hs => (hL s hs).1
  have hF (s : ℂ) (hs : 1 < s.re) :
      LSeries (fun n => (a n : ℂ)) ((r : ℂ) * s) = H s / (s - 1) ^ ((1 : ℝ) : ℂ) := by
    have ht : r < ((r : ℂ) * s).re := by simp; nlinarith
    have hne : (r : ℂ) * s ≠ r := fun h => by simp [h] at ht
    have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr (fun h => by simp [h] at hs)
    rw [(hL _ ht).2, hG _ (by linarith) hne]
    simp only [H, Complex.ofReal_div, Complex.ofReal_one, Complex.cpow_one]
    rw [← mul_sub_one]
    field_simp
  obtain ⟨W, hW, hM, hs⟩ := positive_window
  have ht {w : ℝ → ℝ} (hw : HasSpectrum w) :
      WindowTest (cutoffProfile r a) w (1 - 1) (A / r) := by
    apply sample_test hw (integrable_window (summatory_locallyIntegrable hr ha)
      (profile_polynomial_growth hr ha hc hconv hF))
    intro K T k hT hk hS hK
    simpa [H] using smooth_window_limit hr ha zero_lt_one hconv hU hUre hH hF K hT hk hS hK
  have hlim := unsmooth_windows (cutoff_nonneg ha) (cutoff_mono hr ha) hW hM (ht hs)
    (ht (moment_spectrum hs))
  apply (hlim.comp (Real.tendsto_log_atTop.const_mul_atTop hr)).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx' := zero_lt_one.trans hx
  have ht' : r * Real.log x ∈ Ioi (0 : ℝ) := mul_pos hr (Real.log_pos hx)
  simp [cutoffProfile, ht', realProfile, realSum, mul_div_cancel_left₀ _ hr.ne',
    Real.exp_log hx', Real.exp_neg, Real.rpow_def_of_pos hx', div_eq_mul_inv, mul_comm]

/-! ### Exponential averages of the prime profile -/

private noncomputable def cum (a : ℕ → ℝ) (x : ℝ) :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k

private lemma cum_mono {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) : Monotone (cum a) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (Nat.floor_mono h)) (fun k _ _ => ha k)

private noncomputable def transform (a : ℕ → ℝ) (x : ℝ) :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-t) * cum a (t * x)

-- A prime of height k enters the cumulative sum when t ≥ k / x. Its contribution
-- to the integral is therefore exp (-k / x).
private lemma transform_data {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (ha₀ : a 0 = 0)
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hl : Tendsto (fun x => cum a x / x ^ r) atTop (𝓝 c)) :
    (∀ x : ℝ, 0 < x → HasSum (fun k : ℕ => a k * Real.exp (-(k : ℝ) / x)) (transform a x)) ∧
    (∃ B : ℝ, ∀ x : ℝ, 0 < x → ‖transform a x / x ^ r‖ ≤ B) ∧
    Tendsto (fun x => transform a x / x ^ r) atTop (𝓝 (Real.Gamma (r + 1) * c)) := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hl.eventually_le_const (lt_add_one c))
  let C := c + 1 + cum a X
  have hn (x) : 0 ≤ cum a x := Finset.sum_nonneg fun k _ => ha k
  have hC : 0 ≤ C := add_nonneg (by positivity) (hn _)
  have hb (x : ℝ) (hx : 0 < x) : cum a x / x ^ r ≤ C := by
    rcases le_total X x with h | h
    · exact (hX x h).trans (le_add_of_nonneg_right (hn X))
    by_cases h1 : 1 ≤ x
    · exact (div_le_self (hn x) (Real.one_le_rpow h1 hr.le)).trans
        (((cum_mono ha) h).trans (le_add_of_nonneg_left (by positivity)))
    simp [cum, Nat.floor_eq_zero.mpr (lt_of_not_ge h1), hC]
  let F (x t : ℝ) := Real.exp (-t) * cum a (t * x)
  have hm (x) : Measurable (F x) :=
    (Real.measurable_exp.comp measurable_neg).mul
      ((cum_mono ha).measurable.comp (measurable_id.mul_const x))
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ r) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent (show 0 < r + 1 by positivity)
  have he (x t : ℝ) (hx : 0 < x) (ht : 0 < t) :
      F x t / x ^ r = Real.exp (-t) * t ^ r * (cum a (t * x) / (t * x) ^ r) := by
    rw [Real.mul_rpow ht.le hx.le]
    unfold F
    field_simp
  have hdom (x : ℝ) (hx : 0 < x) : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ‖F x t / x ^ r‖ ≤ Real.exp (-t) * t ^ r * C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [he x t hx ht, Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
      (div_nonneg (hn _) (Real.rpow_nonneg (mul_nonneg ht.le hx.le) _)))]
    exact mul_le_mul_of_nonneg_left (hb _ (mul_pos ht hx))
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
  have hi' (x : ℝ) (hx : 0 < x) : IntegrableOn (F x) (Ioi 0) := by
    have h := (hi.mul_const C).mono' ((hm x).div_const _).aestronglyMeasurable (hdom x hx)
    simpa only [IntegrableOn, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx r).ne'] using
      h.mul_const (x ^ r)
  refine ⟨fun x hx => ?_, ⟨∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ r * C, fun x hx => ?_⟩, ?_⟩
  · let D (k : ℕ) := (Ici ((k : ℝ) / x)).indicator (fun t => a k * Real.exp (-t))
    have hd (t : ℝ) (ht : 0 < t) : HasSum (fun k => D k t) (F x t) := by
      rw [show F x t = ∑ k ∈ Finset.Icc 1 ⌊t * x⌋₊, D k t by
        unfold F cum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have h := (Nat.le_floor_iff (mul_pos ht hx).le).mp (Finset.mem_Icc.mp hk).2
        rw [show D k t = _ from indicator_of_mem (show t ∈ Ici ((k : ℝ) / x) from
          (div_le_iff₀ hx).mpr h) (fun t => a k * Real.exp (-t)), mul_comm]]
      apply hasSum_sum_of_ne_finset_zero
      intro k hk
      by_cases h : k = 0
      · simp [D, h, ha₀]
      exact indicator_of_notMem (fun htk => hk (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h,
        Nat.le_floor ((div_le_iff₀ hx).mp htk)⟩)) _
    have hae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasSum (fun k => D k t) (F x t) :=
      (ae_restrict_mem measurableSet_Ioi).mono hd
    have hs := hasSum_integral_of_dominated_convergence (F := D) D
      (fun k => (show Measurable (D k) from
        (measurable_const.mul (Real.measurable_exp.comp measurable_neg)).indicator
          measurableSet_Ici).aestronglyMeasurable)
      (fun k => ae_of_all _ fun t => (Real.norm_of_nonneg (indicator_nonneg
        (fun _ _ => mul_nonneg (ha k) (Real.exp_pos _).le) t)).le)
      (hae.mono fun _ h => h.summable) ((hi' x hx).congr (hae.mono fun _ h => h.tsum_eq.symm)) hae
    refine hs.congr_fun fun k => ?_
    unfold D
    rw [setIntegral_indicator measurableSet_Ici, integral_const_mul]
    by_cases hk : k = 0
    · simp [hk, ha₀]
    have hkx : 0 < (k : ℝ) / x := by positivity
    rw [inter_eq_right.mpr (Ici_subset_Ioi.mpr hkx), integral_Ici_eq_integral_Ioi,
      integral_exp_neg_Ioi, neg_div]
  · unfold transform
    rw [← integral_div]
    exact norm_integral_le_of_norm_le (hi.mul_const C) (hdom x hx)
  · have hg := Real.Gamma_eq_integral (show 0 < r + 1 by positivity)
    rw [add_sub_cancel_right] at hg
    simp only [transform, ← integral_div, hg, ← integral_mul_const]
    apply tendsto_integral_filter_of_dominated_convergence
      (fun t => Real.exp (-t) * t ^ r * C)
    · exact Eventually.of_forall fun x => ((hm x).div_const _).aestronglyMeasurable
    · exact (eventually_gt_atTop 0).mono hdom
    · exact hi.mul_const C
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply ((hl.comp (tendsto_id.const_mul_atTop (show 0 < t from ht))).const_mul
      (Real.exp (-t) * t ^ r)).congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact (he x t hx ht).symm

private lemma regroup {P : ℕ → Prop} {H : ℕ → ℕ}
    (hf : ∀ n, {m | P m ∧ H m = n}.Finite) {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    {S : ℝ} (hs : HasSum (fun n => (Nat.card {m // P m ∧ H m = n} : ℝ) * w n) S) :
    HasSum (fun m : {m // P m} => w (H m)) S := by
  classical
  let e : (Σ n, {m // P m ∧ H m = n}) ≃ {m // P m} :=
    ⟨fun p => ⟨p.2.1, p.2.2.1⟩, fun m => ⟨H m, m, m.2, rfl⟩,
      by rintro ⟨n, m, hm, rfl⟩; rfl, fun m => rfl⟩
  let f := (fun m : {m // P m} => w (H m)) ∘ e
  have h (n) : HasSum (fun m => f ⟨n, m⟩)
      ((Nat.card {m // P m ∧ H m = n} : ℝ) * w n) := by
    let : Fintype {m // P m ∧ H m = n} := (hf n).fintype
    rw [Nat.card_eq_fintype_card, ← nsmul_eq_mul]
    simpa using (hasSum_fintype (fun _ : {m // P m ∧ H m = n} => w n)).congr_fun
      (g := fun m => f ⟨n, m⟩) (fun m => congrArg w m.2.2)
  apply e.hasSum_iff.mp
  apply hs.sigma_of_hasSum h
  rw [summable_sigma_of_nonneg (f := f) (fun p => hw _)]
  refine ⟨fun n => (h n).summable, hs.summable.congr fun n => (h n).tsum_eq.symm⟩

private lemma zeta_data {r : ℝ} (hr : 0 < r) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (r + 1)) (riemannZeta (r + 1)).re ∧
      0 < (riemannZeta (r + 1)).re := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (r + 1)) := by
    have hab (n : ℕ) : |(n : ℝ) + 1| = n + (1 : ℝ) := abs_of_pos (by positivity)
    simpa only [hab] using
      (Real.summable_one_div_nat_add_rpow 1 (r + 1)).mpr (by linarith)
  have he : riemannZeta (r + 1) =
      ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (r + 1) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hr), Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [he, Complex.ofReal_re]
  exact ⟨hs.hasSum, hs.tsum_pos (fun n => by positivity) 0 (by positivity)⟩

private noncomputable def logSeries (a : ℕ → ℝ) (x : ℝ) :=
  ∑' n : ℕ, transform a (x / (n + 1)) / (n + 1)

private lemma logSeries_data {a : ℕ → ℝ} {r c : ℝ} (hr : 0 < r)
    (hb : ∃ B : ℝ, ∀ x : ℝ, 0 < x → ‖transform a x / x ^ r‖ ≤ B)
    (hl : Tendsto (fun x => transform a x / x ^ r) atTop (𝓝 c)) :
    (∀ x : ℝ, 0 < x → Summable (fun n : ℕ => transform a (x / (n + 1)) / (n + 1))) ∧
    Tendsto (fun x => logSeries a x / x ^ r) atTop (𝓝 (c * (riemannZeta (r + 1)).re)) := by
  obtain ⟨B, hB⟩ := hb
  let w (n : ℕ) := 1 / ((n : ℝ) + 1) ^ (r + 1)
  let F (x : ℝ) (n : ℕ) := transform a (x / (n + 1)) / (n + 1) / x ^ r
  have he (x : ℝ) (hx : 0 < x) (n : ℕ) : F x n =
      transform a (x / (n + 1)) / (x / (n + 1)) ^ r * w n := by
    unfold F w
    rw [Real.div_rpow hx.le (by positivity), Real.rpow_add_one (by positivity)]
    field_simp
  have hd (x : ℝ) (hx : 0 < x) (n : ℕ) : ‖F x n‖ ≤ B * w n := by
    rw [he _ hx, norm_mul, Real.norm_of_nonneg (show 0 ≤ w n by unfold w; positivity)]
    exact mul_le_mul_of_nonneg_right (hB _ (by positivity)) (by unfold w; positivity)
  have hw : HasSum w _ := (zeta_data hr).1
  constructor
  · intro x hx
    have h := (hw.summable.mul_left B).of_norm_bounded (hd x hx)
    simpa only [F, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx r).ne'] using h.mul_right (x ^ r)
  · have ht (n : ℕ) : Tendsto (fun x => F x n) atTop (𝓝 (c * w n)) := by
      apply ((hl.comp (tendsto_id.atTop_div_const
        (show 0 < (n : ℝ) + 1 by positivity))).mul_const (w n)).congr'
      exact (eventually_gt_atTop 0).mono fun x hx => (he x hx n).symm
    rw [← (hw.mul_left c).tsum_eq]
    simp only [logSeries, ← tsum_div_const]
    exact tendsto_tsum_of_dominated_convergence (hw.summable.mul_left B) ht
      ((eventually_gt_atTop 0).mono hd)

/-! ### Euler product over the primes grouped by height -/

private noncomputable def weights (H : ℕ → ℕ) (n : ℕ) : ℝ :=
  {p : ℕ | p.Prime ∧ H p = n}.ncard

private noncomputable def levels (H : ℕ → ℕ) (n : ℕ) : ℝ :=
  Nat.card {m : ℕ // 0 < m ∧ H m = n}

private lemma primes_finite {H : ℕ → ℕ} (h : IsHeightFunction H) (n : ℕ) :
    {p : ℕ | p.Prime ∧ H p = n}.Finite := by
  rcases n with _ | n
  · refine finite_empty.subset ?_
    rintro p ⟨hp, he⟩
    have := h.prime_pos p hp
    omega
  exact h.finite_primes _ n.succ_pos

private lemma levels_finite {H : ℕ → ℕ} (h : IsHeightFunction H) (n : ℕ) :
    {m : ℕ | 0 < m ∧ H m = n}.Finite := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hfin := (finite_Icc 1 n).biUnion fun k hk =>
      ((primes_finite h k).prod (ih (n - k) (by have := hk.1; have := hk.2; omega))).image
        (fun p => p.1 * p.2)
    refine ((finite_singleton 1).union hfin).subset ?_
    rintro m ⟨hm, he⟩
    by_cases h1 : m = 1
    · exact Or.inl h1
    obtain ⟨p, hp, q, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hq := Nat.pos_of_mul_pos_left hm
    rw [h.additive _ _ hp.pos hq] at he
    exact Or.inr (mem_iUnion₂.mpr
      ⟨H p, ⟨h.prime_pos p hp, by omega⟩, (p, q), ⟨⟨hp, rfl⟩, hq,
        by change H q = n - H p; omega⟩, rfl⟩)

private lemma log_prime_sum {H : ℕ → ℕ} (h : IsHeightFunction H)
    (hs : ∀ y : ℝ, 0 < y → HasSum (fun k : ℕ => weights H k * Real.exp (-(k : ℝ) / y))
      (transform (weights H) y)) {x : ℝ} (hx : 0 < x)
    (ht : Summable (fun n : ℕ => transform (weights H) (x / (n + 1)) / (n + 1))) :
    HasSum (fun p : Nat.Primes => -Real.log (1 - Real.exp (-(H p : ℝ) / x)))
      (logSeries (weights H) x) := by
  let f (n : ℕ) (p : Nat.Primes) := Real.exp (-(H p : ℝ) / x) ^ (n + 1) / (n + 1)
  have hrow (n : ℕ) : HasSum (f n) (transform (weights H) (x / (n + 1)) / (n + 1)) := by
    have ht' := hs (x / (n + 1)) (by positivity)
    simp only [weights, Set.ncard_ofPred] at ht'
    have hu := regroup (primes_finite h) (w := fun k => Real.exp (-(k : ℝ) / (x / (n + 1))))
      (fun k => (Real.exp_pos _).le) ht'
    refine (hu.div_const (n + 1 : ℝ)).congr_fun fun p => ?_
    unfold f
    rw [← Real.exp_nat_mul]
    push_cast
    congr 2
    rw [div_div_eq_mul_div]
    ring
  have hcol (p : Nat.Primes) : HasSum (fun n => f n p)
      (-Real.log (1 - Real.exp (-(H p : ℝ) / x))) := by
    apply Real.hasSum_pow_div_log_of_abs_lt_one
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    have hpos : 0 < H p := h.prime_pos p p.prop
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hpos)) hx
  have hsum : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg (f := Function.uncurry f)
      (fun p => by simp only [Function.uncurry, f]; positivity)).mpr
    exact ⟨fun n => (hrow n).summable, ht.congr fun n => (hrow n).tsum_eq.symm⟩
  have he := hsum.hasSum.prod_fiberwise hrow
  have he' := hsum.prod_symm.hasSum.prod_fiberwise hcol
  unfold logSeries
  rw [he.tsum_eq, ← (Equiv.prodComm Nat.Primes ℕ).tsum_eq (Function.uncurry f)]
  exact he'

private lemma log_partition {H : ℕ → ℕ} (h : IsHeightFunction H) {x : ℝ} (hx : 0 < x)
    (hs : HasSum (fun p : Nat.Primes => -Real.log (1 - Real.exp (-(H p : ℝ) / x)))
      (logSeries (weights H) x))
    (ht : Summable (fun n : ℕ => levels H n * Real.exp (-(n : ℝ) / x))) :
    Real.log (∑' n : ℕ, levels H n * Real.exp (-(n : ℝ) / x)) = logSeries (weights H) x := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun m => if 0 < m then Real.exp (-(H m : ℝ) / x) else 0
      map_zero' := by simp
      map_one' := by simp [h.additive.map_one]
      map_mul' := by
        intro m n
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        simp [hm, hn, Nat.mul_pos hm hn, h.additive m n hm hn, add_div, Real.exp_add, mul_comm] }
  have hf (m : ℕ) (hm : 0 < m) : f m = Real.exp (-(H m : ℝ) / x) := ite_eq_left hm
  have hsum : HasSum f (∑' n : ℕ, levels H n * Real.exp (-(n : ℝ) / x)) := by
    apply (hasSum_subtype_iff_of_support_subset (s := {m : ℕ | 0 < m}) (f := f)
      (fun m hm => Nat.pos_of_ne_zero (fun he => hm (by rw [he, map_zero])))).mp
    exact (regroup (levels_finite h) (w := fun k => Real.exp (-(k : ℝ) / x))
      (fun _ => (Real.exp_pos _).le) ht.hasSum).congr_fun fun m => hf m m.2
  have hp := EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := f)
    hsum.summable.norm
  rw [hsum.tsum_eq] at hp
  have he : HasProd (fun p : Nat.Primes => (1 - f p)⁻¹)
      (Real.exp (logSeries (weights H) x)) := by
    apply Real.hasProd_of_hasSum_log
    · intro p
      rw [hf p p.prop.pos, inv_pos, sub_pos, Real.exp_lt_one_iff]
      have hpos : 0 < H p := h.prime_pos p p.prop
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hpos)) hx
    exact hs.congr_fun fun p => by rw [hf p p.prop.pos, Real.log_inv]
  rw [hp.unique he, Real.log_exp]

/-! ### Bounds from level growth -/

private lemma level_log {N : ℕ → ℝ} {b C κ β : ℝ} (hb : 0 < b) (hβ : 0 < β)
    (h : N ~[atTop] fun n : ℕ => b * (n : ℝ) ^ κ * Real.exp (C * (n : ℝ) ^ β)) :
    (∀ᶠ n in atTop, 0 < N n) ∧
    Tendsto (fun n : ℕ => Real.log (N n) / (n : ℝ) ^ β) atTop (𝓝 C) := by
  let v (n : ℕ) := b * (n : ℝ) ^ κ * Real.exp (C * (n : ℝ) ^ β)
  have hv : ∀ᶠ n in atTop, 0 < v n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold v
    positivity
  have hn := h.eventually_pos hv
  refine ⟨hn, ?_⟩
  have ht := (isEquivalent_iff_tendsto_one (hv.mono fun _ hx => hx.ne')).mp h
  have hl := ht.log one_ne_zero
  have hp := (tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog := (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := (((hl.add_const (Real.log b)).div_atTop hp).add
    (hlog.const_mul κ)).add_const C
  rw [mul_zero, zero_add, zero_add] at he
  apply he.congr'
  filter_upwards [hn, hv, eventually_gt_atTop 0] with n hN hvn hn'
  change (Real.log (N n / v n) + Real.log b) / (n : ℝ) ^ β +
    κ * (Real.log n / (n : ℝ) ^ β) + C = _
  rw [Real.log_div hN.ne' hvn.ne']
  unfold v
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul hb.ne' (by positivity), Real.log_rpow (by positivity)]
  field_simp
  ring

private lemma damped_levels {N : ℕ → ℝ} {C β D : ℝ} (hβ : 0 < β)
    (hn : ∀ᶠ n in atTop, 0 < N n)
    (hl : Tendsto (fun n : ℕ => Real.log (N n) / (n : ℝ) ^ β) atTop (𝓝 C))
    (hd : C < D) :
    Summable (fun n : ℕ => N n * Real.exp (-D * (n : ℝ) ^ β)) := by
  have hlog := (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := (hl.add (hlog.const_mul 2)).eventually_le_const (show C + 2 * 0 < D by simpa)
  apply (Real.summable_one_div_nat_rpow.mpr (show (1 : ℝ) < 2 by norm_num)
    ).of_norm_bounded_eventually_nat
  filter_upwards [ht, hn, eventually_gt_atTop 0] with n ht' hn' hn₀
  change Real.log (N n) / (n : ℝ) ^ β + 2 * (Real.log n / (n : ℝ) ^ β) ≤ D at ht'
  rw [← mul_div_assoc, ← add_div, div_le_iff₀ (by positivity)] at ht'
  rw [Real.norm_of_nonneg (by positivity), ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul hn'.ne' (by positivity), Real.log_exp, Real.log_div one_ne_zero (by positivity),
    Real.log_one, Real.log_rpow (by positivity)]
  linarith

private noncomputable def scale (β D : ℝ) (n : ℕ) := (n : ℝ) ^ (1 - β) / (D * β)

-- For D above the growth constant the damped weights are summable. At the chosen
-- scale the remaining exponential is maximal at k = n, by weighted AM–GM.
private lemma saddle_bound {N : ℕ → ℝ} (hn : ∀ n, 0 ≤ N n)
    {β D : ℝ} (hb : 0 < β) (hb' : β < 1) (hd : 0 < D)
    (hs : Summable (fun n : ℕ => N n * Real.exp (-D * (n : ℝ) ^ β)))
    {n : ℕ} (hn' : 0 < n) :
    Summable (fun k : ℕ => N k * Real.exp (-(k : ℝ) / scale β D n)) ∧
    (∑' k : ℕ, N k * Real.exp (-(k : ℝ) / scale β D n)) ≤
      (∑' k : ℕ, N k * Real.exp (-D * (k : ℝ) ^ β)) *
        Real.exp (D * (1 - β) * (n : ℝ) ^ β) := by
  have he : (n : ℝ) ^ β * (n : ℝ) ^ (1 - β) = n := by
    rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
  have h (k : ℕ) : N k * Real.exp (-(k : ℝ) / scale β D n) ≤
      N k * Real.exp (-D * (k : ℝ) ^ β) * Real.exp (D * (1 - β) * (n : ℝ) ^ β) := by
    have hu := Real.geom_mean_le_arith_mean2_weighted hb.le (sub_nonneg.mpr hb'.le)
      (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg n) (by ring)
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (hn k)
    rw [Real.exp_le_exp, scale, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    linear_combination D * hu - D * (1 - β) * he
  have hs' := hs.mul_right (Real.exp (D * (1 - β) * (n : ℝ) ^ β))
  have ht := Summable.of_nonneg_of_le (fun k => mul_nonneg (hn k) (Real.exp_pos _).le) h hs'
  exact ⟨ht, (ht.tsum_le_tsum h hs').trans_eq (tsum_mul_right)⟩

private lemma saddle_comparison {N : ℕ → ℝ} (hn : ∀ n, 0 ≤ N n)
    {β C r K : ℝ} (hb : 0 < β) (hb' : β < 1) (hc : 0 < C)
    (hpos : ∀ᶠ n in atTop, 0 < N n)
    (hl : Tendsto (fun n : ℕ => Real.log (N n) / (n : ℝ) ^ β) atTop (𝓝 C))
    {Z : ℝ → ℝ} (hz : Tendsto (fun x => Z x / x ^ r) atTop (𝓝 K))
    (he : ∀ x : ℝ, 0 < x → Summable (fun k : ℕ => N k * Real.exp (-(k : ℝ) / x)) →
      Real.log (∑' k : ℕ, N k * Real.exp (-(k : ℝ) / x)) = Z x)
    {D : ℝ} (hd : C < D) :
    ∃ L F U : ℕ → ℝ,
      Tendsto (fun n => L n / (n : ℝ) ^ β) atTop (𝓝 (C - D * β)) ∧
      Tendsto (fun n => F n / (n : ℝ) ^ ((1 - β) * r)) atTop (𝓝 (K / (D * β) ^ r)) ∧
      Tendsto (fun n => U n / (n : ℝ) ^ β) atTop (𝓝 (D * (1 - β))) ∧
      ∀ᶠ n in atTop, L n ≤ F n ∧ F n ≤ U n := by
  have hd' := hc.trans hd
  have hs := damped_levels hb hpos hl hd
  let S := ∑' k : ℕ, N k * Real.exp (-D * (k : ℝ) ^ β)
  obtain ⟨m, hm⟩ := hpos.exists
  have hS : 0 < S := hs.tsum_pos (fun k => mul_nonneg (hn k) (Real.exp_pos _).le) m
    (mul_pos hm (Real.exp_pos _))
  refine ⟨fun n => Real.log (N n) - D * β * (n : ℝ) ^ β, fun n => Z (scale β D n),
    fun n => Real.log S + D * (1 - β) * (n : ℝ) ^ β, ?_, ?_, ?_, ?_⟩
  · apply (hl.sub_const (D * β)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn'
    rw [sub_div, mul_div_cancel_right₀ _ (by positivity)]
  · have ht : Tendsto (scale β D) atTop atTop :=
      ((tendsto_rpow_atTop (sub_pos.mpr hb')).comp tendsto_natCast_atTop_atTop
        ).atTop_div_const (mul_pos hd' hb)
    apply ((hz.comp ht).div_const ((D * β) ^ r)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn'
    simp only [Function.comp_apply, scale, Real.div_rpow (by positivity : 0 ≤
      (n : ℝ) ^ (1 - β)) (mul_pos hd' hb).le, Real.rpow_mul (Nat.cast_nonneg n)]
    field_simp
  · have ht := (tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hu := ((tendsto_const_nhds (x := Real.log S)).div_atTop ht).add_const (D * (1 - β))
    rw [zero_add] at hu
    apply hu.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn'
    rw [add_div, mul_div_cancel_right₀ _ (by positivity)]
    rfl
  filter_upwards [hpos, eventually_gt_atTop 0] with n hN hn'
  have hx : 0 < scale β D n := by unfold scale; positivity
  obtain ⟨hs', hu⟩ := saddle_bound hn hb hb' hd' hs hn'
  rw [← he _ hx hs']
  have hlow := hs'.le_tsum n (fun k _ => mul_nonneg (hn k) (Real.exp_pos _).le)
  have hterm := mul_pos hN (Real.exp_pos (-(n : ℝ) / scale β D n))
  constructor
  · have h := Real.log_le_log hterm hlow
    rw [Real.log_mul hN.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    refine le_trans (le_of_eq ?_) h
    rw [scale, Real.rpow_sub (by positivity), Real.rpow_one]
    field_simp
    ring
  · have h := Real.log_le_log (hterm.trans_le hlow) hu
    rwa [Real.log_mul hS.ne' (Real.exp_pos _).ne', Real.log_exp] at h

private lemma smaller_power {f : ℕ → ℝ} {p q c : ℝ} (hp : p < q)
    (h : Tendsto (fun n => f n / (n : ℝ) ^ p) atTop (𝓝 c)) :
    Tendsto (fun n => f n / (n : ℝ) ^ q) atTop (𝓝 0) := by
  have ht := h.mul ((tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, neg_sub, Real.rpow_sub (by positivity : 0 < (n : ℝ))]
  field_simp

-- First compare exponents at one fixed D close to C. Then take D down to C
-- to make the lower and upper bounds agree.
private lemma identify_powers {β C r K : ℝ} (hb : 0 < β) (hb' : β < 1)
    (hc : 0 < C) (hr : 0 < r) (hk : 0 < K)
    (h : ∀ D : ℝ, C < D → ∃ L F U : ℕ → ℝ,
      Tendsto (fun n => L n / (n : ℝ) ^ β) atTop (𝓝 (C - D * β)) ∧
      Tendsto (fun n => F n / (n : ℝ) ^ ((1 - β) * r)) atTop (𝓝 (K / (D * β) ^ r)) ∧
      Tendsto (fun n => U n / (n : ℝ) ^ β) atTop (𝓝 (D * (1 - β))) ∧
      ∀ᶠ n in atTop, L n ≤ F n ∧ F n ≤ U n) :
    β = (1 - β) * r ∧ K / (C * β) ^ r = C * (1 - β) := by
  have hD : ∀ᶠ D in 𝓝[>] C, C < D := self_mem_nhdsWithin
  have hsmall : ∀ᶠ D in 𝓝[>] C, D * β < C :=
    ((continuous_id.mul continuous_const).continuousAt.eventually_lt
      continuousAt_const (mul_lt_of_lt_one_right hc hb')).filter_mono nhdsWithin_le_nhds
  have he : β = (1 - β) * r := by
    obtain ⟨D, hd, hd'⟩ := (hD.and hsmall).exists
    have hd₀ := hc.trans hd
    obtain ⟨L, F, U, hl, hf, hu, hs⟩ := h D hd
    rcases lt_trichotomy β ((1 - β) * r) with hlt | he | hgt
    · have hle := le_of_tendsto_of_tendsto hf (smaller_power hlt hu)
        (hs.mono fun _ hx => div_le_div_of_nonneg_right hx.2 (by positivity))
      exact False.elim ((not_lt.mpr hle) (by positivity))
    · exact he
    have hle := le_of_tendsto_of_tendsto hl (smaller_power hgt hf)
      (hs.mono fun _ hx => div_le_div_of_nonneg_right hx.1 (by positivity))
    linarith
  refine ⟨he, ?_⟩
  have hid : Tendsto (fun D => D) (𝓝[>] C) (𝓝 C) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have ht := tendsto_const_nhds (x := K) |>.div
    ((hid.mul_const β).rpow_const (p := r) (Or.inr hr.le)) (by positivity)
  have hs : ∀ᶠ D in 𝓝[>] C, C - D * β ≤ K / (D * β) ^ r ∧ K / (D * β) ^ r ≤ D * (1 - β) := by
    filter_upwards [hD] with D hd
    obtain ⟨L, F, U, hl, hf, hu, hs⟩ := h D hd
    rw [← he] at hf
    exact ⟨le_of_tendsto_of_tendsto hl hf
      (hs.mono fun _ hx => div_le_div_of_nonneg_right hx.1 (by positivity)),
      le_of_tendsto_of_tendsto hf hu
      (hs.mono fun _ hx => div_le_div_of_nonneg_right hx.2 (by positivity))⟩
  apply le_antisymm (le_of_tendsto_of_tendsto ht (hid.mul_const _) (hs.mono fun _ h => h.2))
  rw [mul_sub, mul_one]
  exact le_of_tendsto_of_tendsto ((hid.mul_const β).const_sub C) ht (hs.mono fun _ h => h.1)

private lemma recover_constant {β C r A z : ℝ} (hb : 0 < β) (hc : 0 < C) (hr : 0 < r)
    (he : β = (1 - β) * r)
    (hk : Real.Gamma (r + 1) * (A / r) * z / (C * β) ^ r = C * (1 - β)) :
    C = (1 + 1 / r) * (A * Real.Gamma (r + 1) * z) ^ (1 / (r + 1)) := by
  have hpow : A * Real.Gamma (r + 1) * z = (C * β) ^ (r + 1) := by
    rw [Real.rpow_add_one (by positivity)]
    rw [div_eq_iff (by positivity)] at hk
    field_simp at hk
    linear_combination hk - C * (C * β) ^ r * he
  rw [hpow, one_div (r + 1), Real.rpow_rpow_inv (by positivity) (by positivity)]
  field_simp
  linear_combination -he

end Helpers

/-- **Identifying the profile from the growth of the levels.** Let $H$ be a height function, for
$k \ge 0$ let $\pi_k$ be the number of primes $p$ with $H(p) = k$, and for $n \ge 0$ let $N_n$ be
the number of integers $m \ge 1$ with $H(m) = n$. Let $r > 0$ and $A > 0$ be real numbers and
suppose that the weights $(\pi_k)$ satisfy Meinardus' hypotheses with exponent $r$, residue $A$
and some continuation $G$. Suppose further that $N_n \sim C_1 n^{\kappa} \exp(C_2 n^{\beta})$ as
$n \to \infty$ for real numbers $C_1 > 0$, $C_2 > 0$, $\kappa$ and $\beta$ with $0 < \beta < 1$.
Then $\beta = r/(r + 1)$, $r = \beta/(1 - \beta)$,
$C_2 = (1 + 1/r)\bigl(A\,\Gamma(r + 1)\,\zeta(r + 1)\bigr)^{1/(r+1)}$, and
$\sum_{k=1}^{\lfloor x \rfloor} \pi_k \sim (A/r)\, x^r$ as the real number $x$ tends to $\infty$.

Source: Hartosh Singh Bal, *Completely Additive Height Functions: Profile Laws, Matula Bounds,
and Inverse Growth*, INTEGERS 26 (2026), Article A116, Corollary 1 (`integers-2026-A116-cor-1`). -/
public theorem heightProfile_identification {H : ℕ → ℕ} (hH : IsHeightFunction H)
    {r A : ℝ} (hr : 0 < r) (hA : 0 < A) {G : ℂ → ℂ}
    (hM : MeinardusHypotheses (fun k => ({p : ℕ | p.Prime ∧ H p = k}.ncard : ℝ)) r A G)
    {C₁ C₂ κ β : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hN : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (Nat.card {m : ℕ // 0 < m ∧ H m = n} : ℝ))
      (fun n : ℕ => C₁ * (n : ℝ) ^ κ * Real.exp (C₂ * (n : ℝ) ^ β))) :
    β = r / (r + 1) ∧ r = β / (1 - β) ∧
      C₂ = (1 + 1 / r) * (A * Real.Gamma (r + 1) * (riemannZeta (r + 1)).re) ^ (1 / (r + 1)) ∧
      Asymptotics.IsEquivalent atTop
        (fun x : ℝ => (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, {p : ℕ | p.Prime ∧ H p = k}.ncard : ℝ))
        (fun x : ℝ => A / r * x ^ r)
    := by
  have hcum : Tendsto (fun x => cum (weights H) x / x ^ r) atTop (nhds (A / r)) :=
    cumulative_limit (a := weights H) (fun _ => Nat.cast_nonneg _) hr hM
  have hz : weights H 0 = 0 := by
    have he : {p : ℕ | p.Prime ∧ H p = 0} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro p ⟨hp, he⟩
      have := hH.prime_pos p hp
      omega
    simp [weights, he]
  obtain ⟨htr, hb, ht⟩ := transform_data (a := weights H) (fun _ => Nat.cast_nonneg _)
    hz hr (div_pos hA hr) hcum
  obtain ⟨hs, hZ⟩ := logSeries_data hr hb ht
  obtain ⟨hp, hl⟩ := level_log (N := levels H) hC₁ hβ0 hN
  have hk := mul_pos (mul_pos (Real.Gamma_pos_of_pos (show 0 < r + 1 by positivity))
    (div_pos hA hr)) (zeta_data hr).2
  obtain ⟨he, hK⟩ := identify_powers hβ0 hβ1 hC₂ hr hk fun _ hd =>
    saddle_comparison (fun n => Nat.cast_nonneg _) hβ0 hβ1 hC₂ hp hl hZ
      (fun x hx => log_partition hH hx (log_prime_sum hH htr hx (hs x hx))) hd
  refine ⟨(eq_div_iff (by positivity)).mpr (by nlinarith),
    (eq_div_iff (by linarith)).mpr (by nlinarith), recover_constant hβ0 hC₂ hr he hK, ?_⟩
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr
  · have h := hcum.div_const (A / r)
    rw [div_self (div_pos hA hr).ne'] at h
    apply h.congr
    intro x
    rw [Pi.div_apply, div_div, mul_comm (x ^ r)]
    rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  positivity

end

end MetaMathlibExt
