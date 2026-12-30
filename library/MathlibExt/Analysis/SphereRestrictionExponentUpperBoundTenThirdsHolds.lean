/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import MathlibExt.Analysis.SphereRestrictionExponentLowerBoundThreeHolds
public import MathlibExt.Analysis.SphereRestrictionExponentUpperBoundInfinityHolds

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

/-!
# The upper bound `10 / 3` for the unit two-sphere restriction exponent

This file defines the row `C₄₆ ≤ 10/3` of Optimization Problem 46a and proves it. The Fourier
extension estimate on the unit sphere and the infimal finite admissible exponent are defined in
`MathlibExt.Analysis.SphereRestrictionExponentLowerBoundThreeHolds`.

## Main definitions

* `MathlibExt.Analysis.SphereRestrictionExponentWanted.upperBoundTenThirds`: the restriction
  exponent is at most `10 / 3`.

## Main results

* `MathlibExt.Analysis.SphereRestrictionExponentWanted.upperBoundTenThirds_holds`: the row holds.

## Outline of the proof

The extension estimate is proved at every exponent `γ` with `10 / 3 < γ ≤ 4`.

1. The surfaces are graphs of phases whose Hessian is close to the identity. This class is closed
   under parabolic rescaling.
2. For three densities on small squares whose normals are transversal, square norms weighted at
   scale `R` and the Loomis--Whitney inequality give a local trilinear estimate, by induction on the
   scale, with a loss of a constant factor for each scale.
3. The kernel of the extension operator decays in height, by one-dimensional van der Corput
   estimates. So data from separated time slabs have almost orthogonal adjoints, and a bound on the
   level sets removes the loss from the trilinear estimate.
4. On small space-time boxes, the extension is compared with an exponential sum over the cells of
   side `1 / n` of a grid, where `n = m * k`. The sum is controlled by one coarse cell of side
   `1 / m`, by two separated parts of a thin strip, or by a transversal triple of cells. Rescaling
   treats the first case, an `L⁴` count of close pair sums the second, and the trilinear estimate
   the third.
5. The best constant over a slab is therefore at most half of itself plus a constant that does not
   depend on the slab, once `m` and then `k` are large. The second case needs `γ > 10 / 3`.
6. Finitely many rotated caps cover the sphere, and the surface measure on each cap is dominated by
   the image of Lebesgue measure under a graph chart.

Source: proof derived here for the `10 / 3` upper-bound row stated in
`WantedExt.Analysis.SphereRestrictionExponentWanted` (Optimization Problems `constants/46a.md` at
commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15` (not read; unverified); T. Tao, "A sharp
bilinear restriction estimate for paraboloids", Geom. Funct. Anal. 13 (2003), no. 6,
1359–1384 (not read; unverified); J. Bourgain and L. Guth, "Bounds on oscillatory integral
operators based on multilinear estimates", Geom. Funct. Anal. 21 (2011), no. 6,
1239–1295 (not read; unverified)).
-/

noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal RealInnerProductSpace ContDiff ComplexConjugate

namespace MathlibExt.Analysis.SphereRestrictionExponentWanted

/-- A product of two reals that are at most `1` is at most `1` if the second is nonnegative. -/
private theorem mul_le_one_real {a b : ℝ} (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb₀ ha).trans hb

/-- The square root on extended nonnegative reals. -/
private abbrev rt (a : ℝ≥0∞) : ℝ≥0∞ := a ^ (1 / 2 : ℝ)

private theorem rt_sq (a : ℝ≥0∞) : rt a ^ 2 = a := by
  rw [rt, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; simp

private theorem rt_mul (a b : ℝ≥0∞) : rt (a * b) = rt a * rt b :=
  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

private theorem rt_mono {a b : ℝ≥0∞} (h : a ≤ b) : rt a ≤ rt b := ENNReal.rpow_le_rpow h
    (by norm_num)

private theorem lintegral_rt_mul_rt_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ a, rt (f a) * rt (g a) ∂μ ≤ rt (∫⁻ a, f a ∂μ) * rt (∫⁻ a, g a ∂μ) :=
  ENNReal.lintegral_mul_norm_pow_le hf.aemeasurable hg.aemeasurable (by norm_num) (by norm_num)
    (by norm_num)

private theorem loomis_whitney (μ : Measure ℝ) [SFinite μ] {f g h : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hh : Measurable (Function.uncurry h)) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, rt (f b c) * rt (g a c) * rt (h a b) ∂μ ∂μ ∂μ ≤
      rt (∫⁻ b, ∫⁻ c, f b c ∂μ ∂μ) * rt (∫⁻ a, ∫⁻ c, g a c ∂μ ∂μ) *
        rt (∫⁻ a, ∫⁻ b, h a b ∂μ ∂μ) := by
  have hf1 (b : ℝ) : Measurable (f b) := hf.comp measurable_prodMk_left
  have hg1 (a : ℝ) : Measurable (g a) := hg.comp measurable_prodMk_left
  have hh1 (a : ℝ) : Measurable (h a) := hh.comp measurable_prodMk_left
  have hF : Measurable fun b ↦ ∫⁻ c, f b c ∂μ := hf.lintegral_prod_right'
  have hG : Measurable fun a ↦ ∫⁻ c, g a c ∂μ := hg.lintegral_prod_right'
  have hH : Measurable fun a ↦ ∫⁻ b, h a b ∂μ := hh.lintegral_prod_right'
  have hrt {k : ℝ → ℝ≥0∞} (hk : Measurable k) : Measurable fun a ↦ rt (k a) := hk.pow_const _
  calc
    _ ≤ ∫⁻ a, ∫⁻ b, rt (∫⁻ c, f b c ∂μ) * rt (∫⁻ c, g a c ∂μ) * rt (h a b) ∂μ ∂μ := by
      refine lintegral_mono fun a ↦ lintegral_mono fun b ↦ ?_
      simp only
      rw [lintegral_mul_const (h a b ^ (1 / 2 : ℝ)) (f := fun c ↦ rt (f b c) * rt (g a c))
        ((hrt (hf1 b)).mul (hrt (hg1 a)))]
      gcongr
      exact lintegral_rt_mul_rt_le (hf1 b) (hg1 a)
    _ = ∫⁻ a, rt (∫⁻ c, g a c ∂μ) * ∫⁻ b, rt (∫⁻ c, f b c ∂μ) * rt (h a b) ∂μ ∂μ := by
      refine lintegral_congr fun a ↦ ?_
      rw [← lintegral_const_mul _ (f := fun b ↦ rt (∫⁻ c, f b c ∂μ) * rt (h a b))
        ((hrt hF).mul (hrt (hh1 a)))]
      refine lintegral_congr fun b ↦ ?_
      ring
    _ ≤ ∫⁻ a, rt (∫⁻ c, g a c ∂μ) * (rt (∫⁻ b, ∫⁻ c, f b c ∂μ ∂μ) * rt (∫⁻ b, h a b ∂μ)) ∂μ := by
      gcongr with a
      exact lintegral_rt_mul_rt_le hF (hh1 a)
    _ = rt (∫⁻ b, ∫⁻ c, f b c ∂μ ∂μ) *
        ∫⁻ a, rt (∫⁻ c, g a c ∂μ) * rt (∫⁻ b, h a b ∂μ) ∂μ := by
      rw [← lintegral_const_mul _ (f := fun a ↦ rt (∫⁻ c, g a c ∂μ) * rt (∫⁻ b, h a b ∂μ))
        ((hrt hG).mul (hrt hH))]
      refine lintegral_congr fun a ↦ ?_
      ring
    _ ≤ rt (∫⁻ b, ∫⁻ c, f b c ∂μ ∂μ) *
        (rt (∫⁻ a, ∫⁻ c, g a c ∂μ ∂μ) * rt (∫⁻ a, ∫⁻ b, h a b ∂μ ∂μ)) := by
      gcongr
      exact lintegral_rt_mul_rt_le hG hH
    _ = _ := by ring

private theorem plancherel {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {G : V → ℂ}
    (hG : Integrable G) (hG2 : MemLp G 2 volume) :
    ∫⁻ x, ‖𝓕 G x‖ₑ ^ 2 = ∫⁻ ξ, ‖G ξ‖ₑ ^ 2 := by
  have hcont : Continuous (𝓕 G) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hG
  set g : Lp ℂ 2 (volume : Measure V) := hG2.toLp G with hg
  have hgG : (g : V → ℂ) =ᵐ[volume] G := hG2.coeFn_toLp
  have hae : ((𝓕 g : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume] 𝓕 G := by
    refine ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp _).locallyIntegrable (by norm_num)) hcont.locallyIntegrable
      fun φ hφ hφc ↦ ?_
    have hφ' : ContDiff ℝ ∞ fun x ↦ (φ x : ℂ) := Complex.ofRealCLM.contDiff.comp hφ
    have hφc' : HasCompactSupport fun x ↦ (φ x : ℂ) := hφc.comp_left Complex.ofReal_zero
    let Φ : SchwartzMap V ℂ := hφc'.toSchwartzMap hφ'
    have hΦ (x) : Φ x = (φ x : ℂ) := rfl
    have h1 : ∫ x, Φ x • (𝓕 g : Lp ℂ 2 (volume : Measure V)) x = ∫ x, (𝓕 Φ) x • g x := by
      rw [← Lp.toTemperedDistribution_apply, ← Lp.toTemperedDistribution_apply,
        ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply]
    have h2 : ∫ x, (𝓕 Φ) x • g x = ∫ x, (𝓕 Φ) x • G x :=
      integral_congr_ae (hgG.mono fun x hx ↦ by simp only [hx])
    have h3 : ∫ x, 𝓕 (Φ : V → ℂ) x • G x = ∫ x, Φ x • 𝓕 G x := by
      have := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
        (L := innerₗ V) Real.continuous_fourierChar (innerSL ℝ).continuous₂
        Φ.integrable hG
      rw [flip_innerₗ] at this
      exact this
    simp only [hΦ] at h1 h3
    simp only [← Complex.coe_smul]
    rw [h1, h2, ← h3]
    rfl
  have h4 : ‖𝓕 g‖ = ‖g‖ := Lp.norm_fourier_eq g
  have h5 : eLpNorm (𝓕 G) 2 volume = eLpNorm G 2 volume := by
    rw [← eLpNorm_congr_ae hae, ← eLpNorm_congr_ae hgG, ← Lp.eNorm_def, ← Lp.eNorm_def,
      ← ofReal_norm, h4, ofReal_norm]
  have h6 := congrArg (fun t : ℝ≥0∞ ↦ t ^ 2) h5
  have h7 (H : V → ℂ) (hH : AEStronglyMeasurable H volume) :
      eLpNorm H 2 volume ^ 2 = ∫⁻ x, ‖H x‖ₑ ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hH,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp
  simpa only [h7 _ hcont.aestronglyMeasurable, h7 _ hG2.aestronglyMeasurable] using h6

/-- Bounded measurable functions. -/
private structure Bdd (f : ℂ → ℂ) : Prop where
  meas : Measurable f
  bdd : ∃ M : ℝ, ∀ ξ, ‖f ξ‖ ≤ M

private theorem Bdd.mul {f g : ℂ → ℂ} (hf : Bdd f) (hg : Bdd g) : Bdd fun ξ ↦ f ξ * g ξ := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨N, hN⟩ := hg.bdd
  refine ⟨hf.meas.mul hg.meas, M * N, fun ξ ↦ ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hM ξ) (hN ξ) (norm_nonneg _) ((norm_nonneg _).trans (hM ξ))

/-- The exponential probability measure on the half-line. -/
private def expM : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun s ↦ ENNReal.ofReal (Real.exp (-s))

private theorem lintegral_expM {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂expM = ∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp (-s)) * f s := by
  rw [expM, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  rfl

private theorem integral_expM (f : ℝ → ℂ) :
    ∫ s, f s ∂expM = ∫ s in Ioi 0, (Real.exp (-s) : ℂ) * f s := by
  rw [expM, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]

private instance instExpMProb : IsProbabilityMeasure expM := by
  constructor
  have h := lintegral_expM (f := fun _ ↦ 1) measurable_const
  simp only [lintegral_const, one_mul, mul_one] at h
  rw [h, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
    (Filter.Eventually.of_forall fun s ↦ (Real.exp_pos _).le), integral_exp_neg_Ioi]
  simp

private theorem Bdd.integrable_expM {F : ℝ → ℂ} (hF : Measurable F) {M : ℝ} (hM : ∀ s, ‖F s‖ ≤ M)
    (ν : Measure ℝ) [IsFiniteMeasure ν] : Integrable F ν :=
  (integrable_const M).mono' hF.aestronglyMeasurable (Filter.Eventually.of_forall hM)

private theorem expM_commute {F M M' : ℝ → ℂ} (hF : Measurable F) {C D : ℝ} (hC : ∀ s, ‖F s‖ ≤ C)
    (hM : ∀ s, HasDerivAt M (M' s) s) (hM' : Measurable M') (hD : ∀ s, ‖M' s‖ ≤ D) :
    ∫ s, M s * F s ∂expM = M 0 * ∫ s, F s ∂expM + ∫ r, M' r * ∫ s, F (r + s) ∂expM ∂expM := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hMc : Continuous M := continuous_iff_continuousAt.2 fun s ↦ (hM s).continuousAt
  let k (s r : ℝ) : ℂ := (Ioi r).indicator (fun s ↦ (Real.exp (-s) : ℂ) * F s) s * M' r
  have hkm : Measurable (Function.uncurry k) := by
    have h1 : MeasurableSet {q : ℝ × ℝ | q.2 < q.1} :=
      measurableSet_lt measurable_snd measurable_fst
    have h2 : Function.uncurry k = {q : ℝ × ℝ | q.2 < q.1}.indicator
        fun q ↦ (Real.exp (-q.1) : ℂ) * F q.1 * M' q.2 := by
      ext ⟨s, r⟩
      by_cases h : r < s <;> simp [Function.uncurry, k, h, indicator]
    rw [h2]
    exact ((((by fun_prop : Measurable fun q : ℝ × ℝ ↦ (Real.exp (-q.1) : ℂ))).mul
      (hF.comp measurable_fst)).mul (hM'.comp measurable_snd)).indicator h1
  have hhalf : IntegrableOn (fun s : ℝ ↦ Real.exp (-(1 / 2) * s)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 (by norm_num)
  have hki : Integrable (Function.uncurry k)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine ((hhalf.mul_prod hhalf).const_mul (C * D)).mono' hkm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ ?_)
    obtain ⟨s, r⟩ := q
    simp only [Function.uncurry, k]
    by_cases h : r < s
    · rw [indicator_of_mem (by exact h), norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      have h3 : Real.exp (-s) ≤ Real.exp (-(1 / 2) * s + -(1 / 2) * r) :=
        Real.exp_le_exp.2 (by linarith)
      calc _ ≤ Real.exp (-(1 / 2) * s + -(1 / 2) * r) * C * D := by
            gcongr <;> [exact hC s; exact hD r]
        _ = _ := by ring
    · rw [indicator_of_notMem (by exact h), zero_mul, norm_zero]
      positivity
  have hswap := integral_integral_swap hki
  have hL (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      ∫ r in Ioi 0, k s r = (Real.exp (-s) : ℂ) * ((M s - M 0) * F s) := by
    have h1 : (fun r ↦ k s r) = (Iio s).indicator
        fun r ↦ (Real.exp (-s) : ℂ) * F s * M' r := by
      ext r
      by_cases h : r < s <;> simp [k, h, indicator]
    rw [h1, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_of_lt hs),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hM r)]
    · ring
    · exact (intervalIntegrable_const (c := D)).mono_fun' hM'.aestronglyMeasurable
        (Filter.Eventually.of_forall hD)
  have hRr (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : ∫ s in Ioi 0, k s r =
      (Real.exp (-r) : ℂ) * (M' r * ∫ s, F (r + s) ∂expM) := by
    have h1 : ∀ s, k s r = (Ioi r).indicator (fun s ↦ (Real.exp (-s) : ℂ) * F s) s * M' r :=
      fun _ ↦ rfl
    simp only [h1]
    rw [integral_mul_const, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
      max_eq_right (le_of_lt hr), integral_expM]
    have h2 := ((measurePreserving_add_left volume r).setIntegral_preimage_emb
      (measurableEmbedding_addLeft r) (fun s ↦ (Real.exp (-s) : ℂ) * F s) (Ioi r))
    rw [← h2]
    simp only [preimage_const_add_Ioi, sub_self]
    rw [mul_comm (M' r), ← mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only
    rw [neg_add, Real.exp_add]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hL, setIntegral_congr_fun measurableSet_Ioi hRr,
    ← integral_expM, ← integral_expM] at hswap
  have hd (s : ℝ) (hs : 0 < s) : ‖M s - M 0‖ ≤ D * s := by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := M) (f' := M') (C := D) (a := 0)
      (b := s) (fun x _ ↦ (hM x).hasDerivWithinAt) (fun x _ ↦ hD x) s ⟨hs.le, le_rfl⟩
    simpa using this
  have hi1 : Integrable (fun s ↦ (M s - M 0) * F s) expM := by
    have h1 : Integrable (fun s ↦ ∫ r in Ioi 0, k s r) (volume.restrict (Ioi 0)) :=
      hki.integral_prod_left
    have h2 : IntegrableOn (fun s ↦ (Real.exp (-s) : ℂ) * ((M s - M 0) * F s)) (Ioi 0) :=
      IntegrableOn.congr_fun h1 hL measurableSet_Ioi
    rw [expM, integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine h2.congr (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]
  have hi2 : Integrable (fun s ↦ M 0 * F s) expM := (Bdd.integrable_expM hF hC expM).const_mul _
  rw [← hswap, ← integral_const_mul, ← integral_add hi2 hi1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only
  ring

/-- The resolvent `(1 + R⁻¹ ∂ₑ)⁻¹`. -/
private def res (R : ℝ) (e : ℂ) (f : ℂ → ℂ) (ξ : ℂ) : ℂ := ∫ s : ℝ, f
    (ξ - ((s / R : ℝ) : ℂ) * e) ∂expM

private theorem measurable_shift (R : ℝ) (e : ℂ) :
    Measurable fun q : ℂ × ℝ ↦ q.1 - ((q.2 / R : ℝ) : ℂ) * e := by fun_prop

private theorem Bdd.res {f : ℂ → ℂ} (hf : Bdd f) (R : ℝ) (e : ℂ) : Bdd (res R e f) := by
  obtain ⟨M, hM⟩ := hf.bdd
  refine ⟨?_, M, fun ξ ↦ ?_⟩
  · exact ((hf.meas.comp (measurable_shift R e)).stronglyMeasurable.integral_prod_right').measurable
  · have := norm_integral_le_of_norm_le_const (μ := expM)
      (Filter.Eventually.of_forall fun s : ℝ ↦ hM (ξ - ((s / R : ℝ) : ℂ) * e))
    simpa [SphereRestrictionExponentWanted.res] using this

private theorem res_mul {f m m' : ℂ → ℂ} (hf : Bdd f) {R : ℝ} {e : ℂ}
    (hm : ∀ ξ, HasDerivAt (fun s : ℝ ↦ m (ξ + s * e)) (m' ξ) 0) (hm' : Bdd m') (ξ : ℂ) :
    res R e (fun ξ ↦ m ξ * f ξ) ξ =
      m ξ * res R e f ξ - res R e (fun ξ ↦ (R : ℂ)⁻¹ * m' ξ * res R e f ξ) ξ := by
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨D, hD⟩ := hm'.bdd
  have hl : Measurable fun s : ℝ ↦ ξ - ((s / R : ℝ) : ℂ) * e := by fun_prop
  have hder (s : ℝ) : HasDerivAt (fun s : ℝ ↦ m (ξ - ((s / R : ℝ) : ℂ) * e))
      (-((R : ℂ)⁻¹ * m' (ξ - ((s / R : ℝ) : ℂ) * e))) s := by
    have h1 := hm (ξ - ((s / R : ℝ) : ℂ) * e)
    have h2 : HasDerivAt (fun r : ℝ ↦ -((r - s) / R)) (-(1 / R)) s :=
      (((hasDerivAt_id s).sub_const s).div_const R).neg
    have h3 := h1.scomp_of_eq s h2 (by simp)
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    · rw [Complex.real_smul]; push_cast; ring
    · simp only [Function.comp]
      congr 1
      push_cast
      ring
  have h := expM_commute (F := fun s : ℝ ↦ f (ξ - ((s / R : ℝ) : ℂ) * e))
    (hf.meas.comp hl) (fun s ↦ hC _) hder ((hm'.meas.comp hl).const_mul _ |>.neg)
    (D := ‖(R : ℂ)⁻¹‖ * D) (fun s ↦ by
      rw [norm_neg, norm_mul]; exact mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _))
  simp only [res]
  rw [h, sub_eq_add_neg (_ * _), ← integral_neg]
  congr 1
  · simp
  · refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    simp only [neg_mul]
    congr 2
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only
    congr 1
    push_cast
    ring

private theorem res_comm {f : ℂ → ℂ} (hf : Bdd f) (R : ℝ) (e e' : ℂ) (ξ : ℂ) :
    res R e (res R e' f) ξ = res R e' (res R e f) ξ := by
  obtain ⟨C, hC⟩ := hf.bdd
  simp only [res]
  have hm : Measurable fun q : ℝ × ℝ ↦
      f (ξ - ((q.1 / R : ℝ) : ℂ) * e - ((q.2 / R : ℝ) : ℂ) * e') := hf.meas.comp (by fun_prop)
  rw [integral_integral_swap]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    simp only
    congr 1
    ring
  · exact (integrable_const C).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ hC _)

private theorem enorm_sq_integral_le {f : ℝ → ℂ} (hf : Measurable f) :
    ‖∫ s, f s ∂expM‖ₑ ^ 2 ≤ ∫⁻ s, ‖f s‖ₑ ^ 2 ∂expM := by
  have h1 : ‖∫ s, f s ∂expM‖ₑ ≤ ∫⁻ s, ‖f s‖ₑ ∂expM := eNorm_integral_le_lintegral_eNorm _
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq expM Real.HolderConjugate.two_two
    hf.eNorm.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ,
    ENNReal.rpow_ofNat, one_pow] at h2
  calc _ ≤ ((∫⁻ s, ‖f s‖ₑ ^ 2 ∂expM) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr; exact h1.trans h2
    _ = _ := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; simp

private theorem lintegral_res_sq_le {f : ℂ → ℂ} (hf : Measurable f) (R : ℝ) (e : ℂ) :
    ∫⁻ ξ, ‖res R e f ξ‖ₑ ^ 2 ≤ ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := by
  have hm := hf.comp (measurable_shift R e)
  calc
    _ ≤ ∫⁻ ξ, ∫⁻ s, ‖f (ξ - ((s / R : ℝ) : ℂ) * e)‖ₑ ^ 2 ∂expM := by
      refine lintegral_mono fun ξ ↦ enorm_sq_integral_le ?_
      exact hm.comp measurable_prodMk_left
    _ = ∫⁻ s, (∫⁻ ξ : ℂ, ‖f (ξ - ((s / R : ℝ) : ℂ) * e)‖ₑ ^ 2) ∂expM := by
      rw [lintegral_lintegral_swap]
      exact (hm.eNorm.pow_const 2).aemeasurable
    _ = ∫⁻ _ : ℝ, (∫⁻ ξ : ℂ, ‖f ξ‖ₑ ^ 2) ∂expM := by
      refine lintegral_congr fun s ↦ ?_
      exact lintegral_sub_right_eq_self (μ := volume) (fun ξ ↦ ‖f ξ‖ₑ ^ 2) _
    _ = _ := by simp

private theorem integrable_res {f : ℂ → ℂ} (hf : Integrable f) (hfm : Measurable f) (R : ℝ)
    (e : ℂ) :
    Integrable (fun q : ℂ × ℝ ↦ f (q.1 - ((q.2 / R : ℝ) : ℂ) * e)) (volume.prod expM) := by
  have hm : Measurable fun q : ℂ × ℝ ↦ f (q.1 - ((q.2 / R : ℝ) : ℂ) * e) :=
    hfm.comp (measurable_shift R e)
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  constructor
  · exact Filter.Eventually.of_forall fun s ↦ hf.comp_sub_right (((s / R : ℝ) : ℂ) * e)
  · have h (s : ℝ) : ∫ ξ, ‖f (ξ - ((s / R : ℝ) : ℂ) * e)‖ = ∫ ξ, ‖f ξ‖ :=
      integral_sub_right_eq_self (μ := volume) (fun ξ ↦ ‖f ξ‖) _
    simp only [h]
    exact integrable_const _

private theorem integral_res {f : ℂ → ℂ} (hf : Integrable f) (hfm : Measurable f) (R : ℝ) (e : ℂ) :
    Integrable (res R e f) ∧ ∫ ξ, res R e f ξ = ∫ ξ, f ξ := by
  have h := integrable_res hf hfm R e
  refine ⟨h.integral_prod_left, ?_⟩
  simp only [res]
  rw [integral_integral_swap h]
  have h (s : ℝ) : ∫ ξ, f (ξ - ((s / R : ℝ) : ℂ) * e) = ∫ ξ, f ξ :=
    integral_sub_right_eq_self (μ := volume) f _
  simp only [h]
  simp

/-- First-derivative test: the oscillatory integral is at most `4 / μ` if `0 < μ ≤ |ψ'|` and
`0 ≤ ψ''`. -/
private theorem vdc_first {ψ ψ' ψ'' : ℝ → ℝ} {a b μ : ℝ} (hab : a ≤ b) (hμ : 0 < μ)
    (h1 : ∀ x ∈ Icc a b, HasDerivAt ψ (ψ' x) x) (h2 : ∀ x ∈ Icc a b, HasDerivAt ψ' (ψ'' x) x)
    (hc : ContinuousOn ψ'' (Icc a b)) (h0 : ∀ x ∈ Icc a b, 0 ≤ ψ'' x)
    (hlow : ∀ x ∈ Icc a b, μ ≤ |ψ' x|) :
    ‖∫ x in a..b, Complex.exp (ψ x * Complex.I)‖ ≤ 4 / μ := by
  have hne (x) (hx : x ∈ Icc a b) : ψ' x ≠ 0 := fun h ↦ by
    have := hlow x hx; rw [h, abs_zero] at this; linarith
  have hψ'c : ContinuousOn ψ' (Icc a b) := fun x hx ↦ (h2 x hx).continuousAt.continuousWithinAt
  have hψc : ContinuousOn ψ (Icc a b) := fun x hx ↦ (h1 x hx).continuousAt.continuousWithinAt
  let u (x : ℝ) : ℂ := ((ψ' x)⁻¹ : ℝ)
  let u' (x : ℝ) : ℂ := (-(ψ'' x) / (ψ' x) ^ 2 : ℝ)
  let v (x : ℝ) : ℂ := -Complex.I * Complex.exp (ψ x * Complex.I)
  let v' (x : ℝ) : ℂ := ψ' x * Complex.exp (ψ x * Complex.I)
  have huI : uIcc a b = Icc a b := uIcc_of_le hab
  have hu : ∀ x ∈ uIcc a b, HasDerivAt u (u' x) x := fun x hx ↦ by
    rw [huI] at hx
    exact HasDerivAt.ofReal_comp (HasDerivAt.inv (h2 x hx) (hne x hx))
  have hv : ∀ x ∈ uIcc a b, HasDerivAt v (v' x) x := fun x hx ↦ by
    rw [huI] at hx
    have h3 := (((HasDerivAt.ofReal_comp (h1 x hx)).mul_const Complex.I).cexp).const_mul
      (-Complex.I)
    refine h3.congr_deriv ?_
    simp only [v']
    linear_combination (-(ψ' x : ℂ) * Complex.exp (ψ x * Complex.I)) * Complex.I_mul_I
  have hu'r : ContinuousOn (fun x ↦ ψ'' x / ψ' x ^ 2) (Icc a b) :=
    hc.div (hψ'c.pow 2) fun x hx ↦ pow_ne_zero 2 (hne x hx)
  have hu'i : IntervalIntegrable u' volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huI]
    exact Complex.continuous_ofReal.comp_continuousOn (hc.neg.div (hψ'c.pow 2)
      fun x hx ↦ pow_ne_zero 2 (hne x hx))
  have hexpc : ContinuousOn (fun x ↦ Complex.exp (ψ x * Complex.I)) (Icc a b) := by fun_prop
  have hv'i : IntervalIntegrable v' volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huI]
    exact (Complex.continuous_ofReal.comp_continuousOn hψ'c).mul hexpc
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'i hv'i
  have heq : ∫ x in a..b, Complex.exp (ψ x * Complex.I) = ∫ x in a..b, u x * v' x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [huI] at hx
    simp only [u, v']
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hne x hx), Complex.ofReal_one, one_mul]
  have hnv (x : ℝ) : ‖v x‖ = 1 := by
    simp only [v, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
  have hinv (x) (hx : x ∈ Icc a b) : |(ψ' x)⁻¹| ≤ 1 / μ := by
    rw [abs_inv, ← one_div]
    exact one_div_le_one_div_of_le hμ (hlow x hx)
  have hnu (x) (hx : x ∈ Icc a b) : ‖u x * v x‖ ≤ 1 / μ := by
    rw [norm_mul, hnv, mul_one, Complex.norm_real]
    exact hinv x hx
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hint : ‖∫ x in a..b, u' x * v x‖ ≤ 2 / μ := by
    have h3 : ‖∫ x in a..b, u' x * v x‖ ≤ ∫ x in a..b, ψ'' x / ψ' x ^ 2 := by
      refine intervalIntegral.norm_integral_le_of_norm_le hab
        (Filter.Eventually.of_forall fun x hx ↦ ?_) (ContinuousOn.intervalIntegrable (by rwa [huI]))
      rw [norm_mul, hnv, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_nonneg (h0 x (Ioc_subset_Icc_self hx)), abs_of_nonneg (sq_nonneg _)]
    have h4 : ∫ x in a..b, ψ'' x / ψ' x ^ 2 = (ψ' a)⁻¹ - (ψ' b)⁻¹ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ -(ψ' x)⁻¹)]
      · ring
      · intro x hx
        rw [huI] at hx
        refine (HasDerivAt.inv (h2 x hx) (hne x hx)).neg.congr_deriv ?_
        ring
      · exact ContinuousOn.intervalIntegrable (by rwa [huI])
    rw [h4] at h3
    have h5 := abs_le.1 (hinv a ha)
    have h6 := abs_le.1 (hinv b hb)
    have : 2 / μ = 1 / μ + 1 / μ := by ring
    linarith [h5.2, h6.1]
  rw [heq, hparts]
  calc _ ≤ ‖u b * v b‖ + ‖u a * v a‖ + ‖∫ x in a..b, u' x * v x‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ 1 / μ + 1 / μ + 2 / μ := add_le_add (add_le_add (hnu b hb) (hnu a ha)) hint
    _ = 4 / μ := by ring

private theorem vdc_second {ψ ψ' ψ'' : ℝ → ℝ} {a b l : ℝ} (hab : a ≤ b) (hl : 0 < l)
    (h1 : ∀ x ∈ Icc a b, HasDerivAt ψ (ψ' x) x) (h2 : ∀ x ∈ Icc a b, HasDerivAt ψ' (ψ'' x) x)
    (hc : ContinuousOn ψ'' (Icc a b)) (hlow : ∀ x ∈ Icc a b, l ≤ ψ'' x) :
    ‖∫ x in a..b, Complex.exp (ψ x * Complex.I)‖ ≤ 10 / Real.sqrt l := by
  set r := Real.sqrt l with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hl
  have hrl : r * r = l := Real.mul_self_sqrt hl.le
  have hψ'c : ContinuousOn ψ' (Icc a b) := fun x hx ↦ (h2 x hx).continuousAt.continuousWithinAt
  have hgrow : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → l * (y - x) ≤ ψ' y - ψ' x := by
    intro x hx y hy hxy
    refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hψ'c
      (fun z hz ↦ (h2 z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ ?_) x hx y hy hxy
    rw [(h2 z (interior_subset hz)).deriv]
    exact hlow z (interior_subset hz)
  have hexpi : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      IntervalIntegrable (fun x ↦ Complex.exp (ψ x * Complex.I)) volume x y := by
    intro x hx y hy
    refine ContinuousOn.intervalIntegrable ?_
    have hψc : ContinuousOn ψ (uIcc x y) := fun z hz ↦
      (h1 z ((ordConnected_Icc.uIcc_subset hx hy) hz)).continuousAt.continuousWithinAt
    fun_prop
  -- the set where the derivative is small is contained in `[c - 1/r, c + 1/r]`
  obtain ⟨c, hcI, hcl, hcr⟩ : ∃ c ∈ Icc a b, (∀ x ∈ Icc a b, x < c → ψ' x ≤ -(l * (c - x))) ∧
      (∀ x ∈ Icc a b, c < x → l * (x - c) ≤ ψ' x) := by
    by_cases ha : 0 ≤ ψ' a
    · refine ⟨a, ⟨le_rfl, hab⟩, fun x hx h ↦ absurd hx.1 (not_le.2 h), fun x hx h ↦ ?_⟩
      linarith [hgrow a ⟨le_rfl, hab⟩ x hx h.le]
    by_cases hb : ψ' b ≤ 0
    · refine ⟨b, ⟨hab, le_rfl⟩, fun x hx h ↦ ?_, fun x hx h ↦ absurd hx.2 (not_le.2 h)⟩
      linarith [hgrow x hx b ⟨hab, le_rfl⟩ h.le]
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc hab hψ'c ⟨(not_le.1 ha).le, (not_le.1 hb).le⟩
    refine ⟨c, hc1, fun x hx h ↦ ?_, fun x hx h ↦ ?_⟩
    · linarith [hgrow x hx c hc1 h.le]
    · linarith [hgrow c hc1 x hx h.le]
  set a' := max a (c - 1 / r) with ha'
  set b' := min b (c + 1 / r) with hb'
  have hir : 0 < 1 / r := by positivity
  have ha'I : a' ∈ Icc a b := ⟨le_max_left _ _, max_le hab (by linarith [hcI.2])⟩
  have hb'I : b' ∈ Icc a b := ⟨le_min hab (by linarith [hcI.1]), min_le_left _ _⟩
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have ha'c : a' ≤ c := max_le hcI.1 (by linarith)
  have hcb' : c ≤ b' := le_min hcI.2 (by linarith)
  have hlr : l * (1 / r) = r := by rw [← hrl]; field_simp
  have hI1 : ‖∫ x in a..a', Complex.exp (ψ x * Complex.I)‖ ≤ 4 / r := by
    rcases eq_or_lt_of_le ha'I.1 with h | h
    · rw [← h, intervalIntegral.integral_same, norm_zero]; positivity
    have hsub : Icc a a' ⊆ Icc a b := Icc_subset_Icc_right ha'I.2
    have hac : a' = c - 1 / r := by
      rcases max_choice a (c - 1 / r) with h' | h'
      · exact absurd (ha'.trans h') h.ne'
      · exact h'
    refine vdc_first h.le hr0 (fun x hx ↦ h1 x (hsub hx)) (fun x hx ↦ h2 x (hsub hx))
      (hc.mono hsub) (fun x hx ↦ hl.le.trans (hlow x (hsub hx))) fun x hx ↦ ?_
    have hxc : x < c := by linarith [hx.2]
    have h3 := hcl x (hsub hx) hxc
    have h4 : l * (1 / r) ≤ l * (c - x) := by gcongr; linarith [hx.2]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hI3 : ‖∫ x in b'..b, Complex.exp (ψ x * Complex.I)‖ ≤ 4 / r := by
    rcases eq_or_lt_of_le hb'I.2 with h | h
    · rw [h, intervalIntegral.integral_same, norm_zero]; positivity
    have hsub : Icc b' b ⊆ Icc a b := Icc_subset_Icc_left hb'I.1
    have hac : b' = c + 1 / r := by
      rcases min_choice b (c + 1 / r) with h' | h'
      · exact absurd (hb'.trans h') h.ne
      · exact h'
    refine vdc_first h.le hr0 (fun x hx ↦ h1 x (hsub hx)) (fun x hx ↦ h2 x (hsub hx))
      (hc.mono hsub) (fun x hx ↦ hl.le.trans (hlow x (hsub hx))) fun x hx ↦ ?_
    have hxc : c < x := by linarith [hx.1]
    have h3 := hcr x (hsub hx) hxc
    have h4 : l * (1 / r) ≤ l * (x - c) := by gcongr; linarith [hx.1]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hI2 : ‖∫ x in a'..b', Complex.exp (ψ x * Complex.I)‖ ≤ 2 / r := by
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a') (b := b') (C := 1)
      (f := fun x ↦ Complex.exp (ψ x * Complex.I))
      (fun x _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    refine h3.trans ?_
    rw [one_mul, abs_of_nonneg (by linarith)]
    have h4 : c - 1 / r ≤ a' := le_max_right _ _
    have h5 : b' ≤ c + 1 / r := min_le_right _ _
    have : 2 / r = 1 / r + 1 / r := by ring
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hexpi a haI a' ha'I)
    (hexpi a' ha'I b hbI),
    ← intervalIntegral.integral_add_adjacent_intervals (hexpi a' ha'I b' hb'I)
      (hexpi b' hb'I b hbI)]
  calc _ ≤ 4 / r + (2 / r + 4 / r) :=
        (norm_add_le _ _).trans (add_le_add hI1 ((norm_add_le _ _).trans (add_le_add hI2 hI3)))
    _ = 10 / r := by ring

/-- The weighted square norm at spatial scale `R`. -/
private def wnorm (R : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ := ∫⁻ ξ, ‖res R 1 (res R Complex.I f) ξ‖ₑ ^ 2

private theorem wnorm_le {f : ℂ → ℂ} (hf : Bdd f) (R : ℝ) : wnorm R f ≤ ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 :=
  (lintegral_res_sq_le (hf.res R _).meas R 1).trans (lintegral_res_sq_le hf.meas R _)

/-- A multiplier with derivative bounds adapted to scale `R`, supported in `D`. -/
private structure Mult (m m₁ m₂ m₁₂ : ℂ → ℂ) (R C : ℝ) (D : Set ℂ) : Prop where
  d1 : ∀ ξ, HasDerivAt (fun s : ℝ ↦ m (ξ + s * 1)) (m₁ ξ) 0
  d2 : ∀ ξ, HasDerivAt (fun s : ℝ ↦ m (ξ + s * Complex.I)) (m₂ ξ) 0
  d12 : ∀ ξ, HasDerivAt (fun s : ℝ ↦ m₂ (ξ + s * 1)) (m₁₂ ξ) 0
  hm : Measurable m
  hm1 : Measurable m₁
  hm2 : Measurable m₂
  hm12 : Measurable m₁₂
  b0 : ∀ ξ, ‖m ξ‖ ≤ C
  b1 : ∀ ξ, ‖m₁ ξ‖ ≤ C * R
  b2 : ∀ ξ, ‖m₂ ξ‖ ≤ C * R
  b12 : ∀ ξ, ‖m₁₂ ξ‖ ≤ C * R ^ 2
  s0 : ∀ ξ, ξ ∉ D → m ξ = 0
  s1 : ∀ ξ, ξ ∉ D → m₁ ξ = 0
  s2 : ∀ ξ, ξ ∉ D → m₂ ξ = 0
  s12 : ∀ ξ, ξ ∉ D → m₁₂ ξ = 0

private theorem res_sub {f g : ℂ → ℂ} (hf : Bdd f) (hg : Bdd g) (R : ℝ) (e ξ : ℂ) :
    res R e (fun ξ ↦ f ξ - g ξ) ξ = res R e f ξ - res R e g ξ := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨N, hN⟩ := hg.bdd
  have hl : Measurable fun s : ℝ ↦ ξ - ((s / R : ℝ) : ℂ) * e := by fun_prop
  exact integral_sub (Bdd.integrable_expM (hf.meas.comp hl) (fun s ↦ hM _) _)
    (Bdd.integrable_expM (hg.meas.comp hl) (fun s ↦ hN _) _)

private theorem Bdd.sub {f g : ℂ → ℂ} (hf : Bdd f) (hg : Bdd g) : Bdd fun ξ ↦ f ξ - g ξ := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨N, hN⟩ := hg.bdd
  exact ⟨hf.meas.sub hg.meas, M + N, fun ξ ↦ (norm_sub_le _ _).trans (add_le_add (hM ξ) (hN ξ))⟩

private theorem Mult.identity {m m₁ m₂ m₁₂ : ℂ → ℂ} {R C : ℝ} {D : Set ℂ}
    (h : Mult m m₁ m₂ m₁₂ R C D)
    {f : ℂ → ℂ} (hf : Bdd f) :
    let u := res R 1 (res R Complex.I f)
    Bdd u ∧ res R 1 (res R Complex.I fun ξ ↦ m ξ * f ξ) = fun ξ ↦
      (m ξ * u ξ - res R 1 (fun ξ ↦ (R : ℂ)⁻¹ * m₁ ξ * u ξ) ξ) -
      res R Complex.I (fun ξ ↦ (R : ℂ)⁻¹ * m₂ ξ * u ξ -
        res R 1 (fun ξ ↦ (R : ℂ)⁻¹ * ((R : ℂ)⁻¹ * m₁₂ ξ) * u ξ) ξ) ξ := by
  intro u
  have hg := hf.res R Complex.I
  have hu : Bdd u := hg.res R 1
  have hB0 : Bdd m := ⟨h.hm, _, h.b0⟩
  have hB1 : Bdd m₁ := ⟨h.hm1, _, h.b1⟩
  have hB2 : Bdd m₂ := ⟨h.hm2, _, h.b2⟩
  have hB12 : Bdd m₁₂ := ⟨h.hm12, _, h.b12⟩
  have hc : Bdd fun _ : ℂ ↦ (R : ℂ)⁻¹ := ⟨measurable_const, _, fun _ ↦ le_rfl⟩
  refine ⟨hu, funext fun ξ ↦ ?_⟩
  have h1 : res R Complex.I (fun ξ ↦ m ξ * f ξ) = fun ξ ↦ m ξ * res R Complex.I f ξ -
      res R Complex.I (fun ξ ↦ (R : ℂ)⁻¹ * m₂ ξ * res R Complex.I f ξ) ξ :=
    funext fun ξ ↦ res_mul hf h.d2 hB2 ξ
  have h2 : res R 1 (fun ξ ↦ (R : ℂ)⁻¹ * m₂ ξ * res R Complex.I f ξ) = fun ξ ↦
      (R : ℂ)⁻¹ * m₂ ξ * u ξ - res R 1 (fun ξ ↦ (R : ℂ)⁻¹ * ((R : ℂ)⁻¹ * m₁₂ ξ) * u ξ) ξ :=
    funext fun ξ ↦ res_mul hg (fun ξ ↦ (h.d12 ξ).const_mul _) (hc.mul hB12) ξ
  rw [h1, res_sub (hB0.mul hg) (((hc.mul hB2).mul hg).res R _),
    res_mul hg h.d1 hB1 ξ, res_comm ((hc.mul hB2).mul hg), h2]

private theorem lintegral_sq_sub_le {f g : ℂ → ℂ} (hf : Measurable f) :
    ∫⁻ ξ, ‖f ξ - g ξ‖ₑ ^ 2 ≤ 2 * (∫⁻ ξ, ‖f ξ‖ₑ ^ 2) + 2 * ∫⁻ ξ, ‖g ξ‖ₑ ^ 2 := by
  rw [← lintegral_const_mul' _ _ (by norm_num), ← lintegral_const_mul' _ _ (by norm_num),
    ← lintegral_add_left ((hf.eNorm.pow_const 2).const_mul _)]
  refine lintegral_mono fun ξ ↦ ?_
  calc _ ≤ (‖f ξ‖ₑ + ‖g ξ‖ₑ) ^ 2 := by gcongr; exact eNorm_sub_le
    _ ≤ 2 * (‖f ξ‖ₑ ^ 2 + ‖g ξ‖ₑ ^ 2) := by
        have h := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖f ξ‖ₑ ‖g ξ‖ₑ (p := 2) (by norm_num)
        norm_num at h
        exact h
    _ = _ := by ring

private theorem lintegral_sq_mul_le {m u : ℂ → ℂ} {C : ℝ} (h : ∀ ξ, ‖m ξ‖ ≤ C) :
    ∫⁻ ξ, ‖m ξ * u ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (C ^ 2) * ∫⁻ ξ, ‖u ξ‖ₑ ^ 2 := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (h 0)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ ↦ ?_
  rw [eNorm_mul, mul_pow, ENNReal.ofReal_pow hC]
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h ξ)

private theorem Mult.bounds {m m₁ m₂ m₁₂ : ℂ → ℂ} {R C : ℝ} {D : Set ℂ} (h : Mult m m₁ m₂ m₁₂ R C D)
    (hR : 0 < R) : (∀ ξ, ‖(R : ℂ)⁻¹ * m₁ ξ‖ ≤ C) ∧ (∀ ξ, ‖(R : ℂ)⁻¹ * m₂ ξ‖ ≤ C) ∧
      ∀ ξ, ‖(R : ℂ)⁻¹ * ((R : ℂ)⁻¹ * m₁₂ ξ)‖ ≤ C := by
  have hn : ‖(R : ℂ)⁻¹‖ = R⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
  refine ⟨fun ξ ↦ ?_, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · rw [norm_mul, hn, inv_mul_le_iff₀ hR, mul_comm]; exact h.b1 ξ
  · rw [norm_mul, hn, inv_mul_le_iff₀ hR, mul_comm]; exact h.b2 ξ
  · rw [norm_mul, norm_mul, hn, inv_mul_le_iff₀ hR, inv_mul_le_iff₀ hR]
    exact (h.b12 ξ).trans (by ring_nf; rfl)

private theorem Mult.wnorm_le {m m₁ m₂ m₁₂ : ℂ → ℂ} {R C : ℝ} {D : Set ℂ}
    (h : Mult m m₁ m₂ m₁₂ R C D)
    (hR : 0 < R) {f : ℂ → ℂ} (hf : Bdd f) :
    wnorm R (fun ξ ↦ m ξ * f ξ) ≤ ENNReal.ofReal (16 * C ^ 2) * wnorm R f := by
  obtain ⟨hu, hid⟩ := h.identity hf
  obtain ⟨k1, k2, k12⟩ := h.bounds hR
  have hB0 : Bdd m := ⟨h.hm, _, h.b0⟩
  have hB1 : Bdd fun ξ ↦ (R : ℂ)⁻¹ * m₁ ξ := ⟨h.hm1.const_mul _, _, k1⟩
  have hB2 : Bdd fun ξ ↦ (R : ℂ)⁻¹ * m₂ ξ := ⟨h.hm2.const_mul _, _, k2⟩
  have hB12 : Bdd fun ξ ↦ (R : ℂ)⁻¹ * ((R : ℂ)⁻¹ * m₁₂ ξ) :=
    ⟨(h.hm12.const_mul _).const_mul _, _, k12⟩
  have e1 := lintegral_sq_mul_le (u := res R 1 (res R Complex.I f)) h.b0
  have e2 := (lintegral_res_sq_le (hB1.mul hu).meas R 1).trans (lintegral_sq_mul_le k1)
  have e3 := lintegral_sq_mul_le (u := res R 1 (res R Complex.I f)) k2
  have e4 := (lintegral_res_sq_le (hB12.mul hu).meas R 1).trans (lintegral_sq_mul_le k12)
  have e5 := (lintegral_res_sq_le ((hB2.mul hu).sub ((hB12.mul hu).res R 1)).meas R Complex.I).trans
    (lintegral_sq_sub_le (g := res R 1 _) (hB2.mul hu).meas)
  have e6 := lintegral_sq_sub_le (g := res R 1 fun ξ ↦ (R : ℂ)⁻¹ * m₁ ξ *
    res R 1 (res R Complex.I f) ξ)
    (hB0.mul hu).meas
  rw [wnorm, hid]
  refine (lintegral_sq_sub_le ((hB0.mul hu).sub ((hB1.mul hu).res R 1)).meas).trans ?_
  set w := ENNReal.ofReal (C ^ 2) * wnorm R f with hw
  calc _ ≤ 2 * (2 * w + 2 * w) + 2 * (2 * w + 2 * w) := by
        gcongr
        · exact e6.trans (by gcongr <;> [exact e1; exact e2])
        · exact e5.trans (by gcongr <;> [exact e3; exact e4])
    _ = 16 * w := by ring
    _ = _ := by
      rw [hw, ← mul_assoc, ENNReal.ofReal_mul (by norm_num)]
      congr 2
      norm_num

private theorem Mult.enorm_integral_le {m m₁ m₂ m₁₂ : ℂ → ℂ} {R C : ℝ} {D : Set ℂ}
    (h : Mult m m₁ m₂ m₁₂ R C D) (hR : 0 < R) (hD : MeasurableSet D) (hD' : volume D ≠ ⊤)
    {f : ℂ → ℂ} (hf : Bdd f) :
    ‖∫ ξ, m ξ * f ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (16 * C ^ 2) * volume D * wnorm R f := by
  obtain ⟨hu, hid⟩ := h.identity hf
  obtain ⟨k1, k2, k12⟩ := h.bounds hR
  set u := res R 1 (res R Complex.I f) with hudef
  have hi {n g : ℂ → ℂ} (hn : Bdd n) (hg : Bdd g) (hs : ∀ ξ, ξ ∉ D → n ξ = 0) :
      Integrable fun ξ ↦ n ξ * g ξ := by
    obtain ⟨M, hM⟩ := (hn.mul hg).bdd
    have h1 : Integrable (D.indicator fun _ ↦ M) :=
      (integrable_indicator_iff hD).2 (integrableOn_const hD')
    refine h1.mono' (hn.mul hg).meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ D
    · rw [indicator_of_mem hξ]; exact hM ξ
    · rw [indicator_of_notMem hξ, hs ξ hξ, zero_mul, norm_zero]
  have hB0 : Bdd m := ⟨h.hm, _, h.b0⟩
  have hB1 : Bdd fun ξ ↦ (R : ℂ)⁻¹ * m₁ ξ := ⟨h.hm1.const_mul _, _, k1⟩
  have hB2 : Bdd fun ξ ↦ (R : ℂ)⁻¹ * m₂ ξ := ⟨h.hm2.const_mul _, _, k2⟩
  have hB12 : Bdd fun ξ ↦ (R : ℂ)⁻¹ * ((R : ℂ)⁻¹ * m₁₂ ξ) :=
    ⟨(h.hm12.const_mul _).const_mul _, _, k12⟩
  have i0 := hi hB0 hf h.s0
  have i0u := hi hB0 hu h.s0
  have i1 := hi hB1 hu fun ξ hξ ↦ by simp [h.s1 ξ hξ]
  have i2 := hi hB2 hu fun ξ hξ ↦ by simp [h.s2 ξ hξ]
  have i12 := hi hB12 hu fun ξ hξ ↦ by simp [h.s12 ξ hξ]
  have j1 := integral_res i0 (hB0.mul hf).meas R Complex.I
  have j2 := integral_res j1.1 ((hB0.mul hf).res R _).meas R 1
  have j3 := integral_res i1 (hB1.mul hu).meas R 1
  have j4 := integral_res i12 (hB12.mul hu).meas R 1
  have j5 := integral_res (i2.sub j4.1) ((hB2.mul hu).sub ((hB12.mul hu).res R 1)).meas R Complex.I
  have hkey : ∫ ξ, m ξ * f ξ = ∫ ξ, (m ξ - (R : ℂ)⁻¹ * m₁ ξ - ((R : ℂ)⁻¹ * m₂ ξ -
      (R : ℂ)⁻¹ * ((R : ℂ)⁻¹ * m₁₂ ξ))) * u ξ := by
    have a1 := integral_sub (i0u.sub j3.1) j5.1
    have a2 := integral_sub i0u j3.1
    have a3 := integral_sub i2 j4.1
    have a4 := integral_sub i0u i1
    have a5 := integral_sub i2 i12
    have a6 := integral_sub (i0u.sub i1) (i2.sub i12)
    have a7 := j5.2
    simp only [Pi.sub_apply] at a1 a2 a3 a4 a5 a6
    calc _ = ∫ ξ, res R 1 (res R Complex.I fun ξ ↦ m ξ * f ξ) ξ := by rw [j2.2, j1.2]
      _ = _ := by
        rw [hid]
        refine a1.trans ?_
        rw [a2]
        refine (congrArg _ (a7.trans a3)).trans ?_
        rw [j3.2, j4.2, ← a4, ← a5, ← a6]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        simp only
        ring
  set M : ℂ → ℂ := fun ξ ↦ m ξ - (R : ℂ)⁻¹ * m₁ ξ - ((R : ℂ)⁻¹ * m₂ ξ -
      (R : ℂ)⁻¹ * ((R : ℂ)⁻¹ * m₁₂ ξ)) with hM
  have hMb (ξ : ℂ) : ‖M ξ‖ ≤ 4 * C := by
    have a1 := norm_sub_le (m ξ - (R : ℂ)⁻¹ * m₁ ξ) ((R : ℂ)⁻¹ * m₂ ξ -
      (R : ℂ)⁻¹ * ((R : ℂ)⁻¹ * m₁₂ ξ))
    have a2 := norm_sub_le (m ξ) ((R : ℂ)⁻¹ * m₁ ξ)
    have a3 := norm_sub_le ((R : ℂ)⁻¹ * m₂ ξ) ((R : ℂ)⁻¹ * ((R : ℂ)⁻¹ * m₁₂ ξ))
    linarith [h.b0 ξ, k1 ξ, k2 ξ, k12 ξ]
  have hC : 0 ≤ C := (norm_nonneg _).trans (h.b0 0)
  have hbound : ‖∫ ξ, m ξ * f ξ‖ₑ ≤ ENNReal.ofReal (4 * C) *
      ((volume D) ^ (1 / 2 : ℝ) * (wnorm R f) ^ (1 / 2 : ℝ)) := by
    rw [hkey]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc _ ≤ ∫⁻ ξ, ENNReal.ofReal (4 * C) * (D.indicator (fun _ ↦ 1) ξ * ‖u ξ‖ₑ) := by
          refine lintegral_mono fun ξ ↦ ?_
          by_cases hξ : ξ ∈ D
          · rw [indicator_of_mem hξ, one_mul, eNorm_mul]
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hMb ξ)
          · simp [h.s0 ξ hξ, h.s1 ξ hξ, h.s2 ξ hξ, h.s12 ξ hξ]
      _ = ENNReal.ofReal (4 * C) * ∫⁻ ξ, D.indicator (fun _ ↦ 1) ξ * ‖u ξ‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          gcongr
          have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
            (f := D.indicator fun _ ↦ (1 : ℝ≥0∞)) (g := fun ξ ↦ ‖u ξ‖ₑ)
            (measurable_const.indicator hD).aemeasurable hu.meas.eNorm.aemeasurable
          refine h1.trans (le_of_eq ?_)
          congr 2
          · have : ∀ ξ, D.indicator (fun _ ↦ (1 : ℝ≥0∞)) ξ ^ (2 : ℝ) =
                D.indicator (fun _ ↦ (1 : ℝ≥0∞)) ξ := fun ξ ↦ by
              by_cases hξ : ξ ∈ D <;> simp [hξ]
            simp only [this]
            rw [lintegral_indicator_const hD, one_mul]
          · simp [wnorm, hudef]
  calc _ ≤ (ENNReal.ofReal (4 * C) *
      ((volume D) ^ (1 / 2 : ℝ) * (wnorm R f) ^ (1 / 2 : ℝ))) ^ 2 := by gcongr
    _ = _ := by
      have hs (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; simp
      rw [mul_pow, mul_pow, hs, hs, ← ENNReal.ofReal_pow (by positivity), ← mul_assoc]
      congr 3
      ring

private theorem fourier_res {f : ℂ → ℂ} (hf : Integrable f) (hfm : Measurable f) {R : ℝ} (e x : ℂ) :
    𝓕 (res R e f) x = (1 + (2 * Real.pi * (⟪e, x⟫ / R) : ℝ) * Complex.I)⁻¹ * 𝓕 f x := by
  set a : ℝ := 2 * Real.pi * (⟪e, x⟫ / R) with ha
  have hint := integrable_res hf hfm R e
  have hint' : Integrable (Function.uncurry fun (ξ : ℂ) (s : ℝ) ↦
      (Real.fourierChar (-⟪ξ, x⟫) : ℂ) * f (ξ - ((s / R : ℝ) : ℂ) * e)) (volume.prod expM) := by
    refine hint.norm.mono' ?_ (Filter.Eventually.of_forall fun q ↦ ?_)
    · have h1 : Continuous fun q : ℂ × ℝ ↦ (Real.fourierChar (-⟪q.1, x⟫) : ℂ) := by fun_prop
      exact h1.aestronglyMeasurable.mul hint.aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, Circle.norm_coe, one_mul, le_refl]
  have h1 : 𝓕 (res R e f) x = ∫ ξ, ∫ s, (Real.fourierChar (-⟪ξ, x⟫) : ℂ) *
      f (ξ - ((s / R : ℝ) : ℂ) * e) ∂expM := by
    rw [Real.fourier_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [res, Circle.smul_def, smul_eq_mul]
    rw [integral_const_mul]
  rw [h1, integral_integral_swap hint']
  have h2 (s : ℝ) : ∫ ξ : ℂ, (Real.fourierChar (-⟪ξ, x⟫) : ℂ) * f (ξ - ((s / R : ℝ) : ℂ) * e) =
      Complex.exp ((-(a : ℂ) * Complex.I) * s) * 𝓕 f x := by
    rw [← integral_add_right_eq_self (μ := volume) _ (((s / R : ℝ) : ℂ) * e), Real.fourier_eq,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, add_sub_cancel_right]
    rw [← mul_assoc]
    congr 1
    have h3 : ⟪ξ + ((s / R : ℝ) : ℂ) * e, x⟫ = ⟪ξ, x⟫ + s / R * ⟪e, x⟫ := by
      rw [inner_add_left, ← Complex.real_smul, real_inner_smul_left]
    rw [h3, neg_add, add_comm, AddChar.map_add_eq_mul, Circle.coe_mul]
    congr 1
    rw [Real.fourierChar_apply]
    congr 1
    rw [ha]
    push_cast
    ring
  simp only [h2]
  rw [integral_mul_const, integral_expM]
  congr 1
  have h4 : ∀ s : ℝ, (Real.exp (-s) : ℂ) * Complex.exp ((-(a : ℂ) * Complex.I) * s) =
      Complex.exp ((-(1 + a * Complex.I)) * s) := fun s ↦ by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [h4]
  rw [integral_exp_mul_complex_Ioi (by simp)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [neg_div_neg_eq, one_div]

private theorem Bdd.memLp_two {f : ℂ → ℂ} (hf : Bdd f) (hfi : Integrable f) : MemLp f 2 volume := by
  obtain ⟨M, hM⟩ := hf.bdd
  refine (memLp_two_iff_integrable_sq_norm hf.meas.aestronglyMeasurable).2
    ((hfi.norm.const_mul M).mono' (hf.meas.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hM ξ) (norm_nonneg _)

/-- The spatial weight. -/
private def wt (R : ℝ) (x : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + (2 * Real.pi * (x.re / R)) ^ 2)⁻¹) *
    ENNReal.ofReal ((1 + (2 * Real.pi * (x.im / R)) ^ 2)⁻¹)

private theorem measurable_wt (R : ℝ) : Measurable (wt R) := by unfold wt; fun_prop

private theorem enorm_inv_sq (a : ℝ) :
    ‖(1 + (a : ℝ) * Complex.I)⁻¹‖ₑ ^ 2 = ENNReal.ofReal ((1 + a ^ 2)⁻¹) := by
  have h : ‖(1 : ℂ) + a * Complex.I‖ ^ 2 = 1 + a ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_inv, inv_pow, h]

private theorem wnorm_eq {f : ℂ → ℂ} (hf : Bdd f) (hfi : Integrable f) (R : ℝ) :
    wnorm R f = ∫⁻ x, ‖𝓕 f x‖ₑ ^ 2 * wt R x := by
  have h1 := integral_res hfi hf.meas R Complex.I
  have h2 := integral_res h1.1 (hf.res R _).meas R 1
  have hL2 : MemLp (res R 1 (res R Complex.I f)) 2 volume :=
    ((hf.res R Complex.I).res R 1).memLp_two h2.1
  rw [wnorm, ← plancherel h2.1 hL2]
  refine lintegral_congr fun x ↦ ?_
  rw [fourier_res h1.1 (hf.res R _).meas, fourier_res hfi hf.meas, eNorm_mul, eNorm_mul, mul_pow,
    mul_pow, enorm_inv_sq, enorm_inv_sq, wt, ← mul_assoc, mul_comm]
  congr 3 <;> simp [Complex.inner]

/-- Modulation by a character. -/
private def chr (y ξ : ℂ) : ℂ := (Real.fourierChar (-⟪ξ, y⟫) : ℂ)

private theorem fourier_chr_mul (y : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    𝓕 (fun ξ ↦ chr y ξ * f ξ) x = 𝓕 f (x + y) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [chr, Circle.smul_def, smul_eq_mul, ← mul_assoc, inner_add_right]
  rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  congr 3
  ring

private theorem Bdd.chr_mul {f : ℂ → ℂ} (hf : Bdd f) (y : ℂ) : Bdd fun ξ ↦ chr y ξ * f ξ := by
  refine Bdd.mul ⟨?_, 1, fun ξ ↦ by rw [chr, Circle.norm_coe]⟩ hf
  have h1 : Continuous fun ξ : ℂ ↦ chr y ξ := by unfold chr; fun_prop
  exact h1.measurable

private theorem wnorm_chr {f : ℂ → ℂ} (hf : Bdd f) (hfi : Integrable f) (R : ℝ) (y : ℂ) :
    wnorm R (fun ξ ↦ chr y ξ * f ξ) = ∫⁻ x, ‖𝓕 f x‖ₑ ^ 2 * wt R (x - y) := by
  have hi : Integrable fun ξ ↦ chr y ξ * f ξ :=
    hfi.norm.mono' (hf.chr_mul y).meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ by
      rw [norm_mul, chr, Circle.norm_coe, one_mul])
  rw [wnorm_eq (hf.chr_mul y) hi]
  simp only [fourier_chr_mul]
  rw [← lintegral_add_right_eq_self (μ := volume) (fun x ↦ ‖𝓕 f x‖ₑ ^ 2 * wt R (x - y)) y]
  simp

/-- The linear map with columns `u` and `v`. -/
private def linUV (u v : ℂ) : ℂ →ₗ[ℝ] ℂ := Matrix.toLin Complex.basisOneI Complex.basisOneI
  !![u.re, v.re; u.im, v.im]

private theorem linUV_apply (u v z : ℂ) : linUV u v z = z.re * u + z.im * v := by
  apply Complex.ext <;>
  simp [linUV, Matrix.toLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem linUV_det (u v : ℂ) : LinearMap.det (linUV u v) = u.re * v.im - v.re * u.im := by
  rw [linUV, LinearMap.det_toLin, Matrix.det_fin_two_of]

private theorem lintegral_linUV {u v : ℂ} (h : u.re * v.im - v.re * u.im ≠ 0) {G : ℂ → ℝ≥0∞}
    (hG : Measurable G) : ∫⁻ a : ℝ, ∫⁻ b : ℝ, G (a * u + b * v) =
      ENNReal.ofReal |(u.re * v.im - v.re * u.im)⁻¹| * ∫⁻ x, G x := by
  have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure ℂ))
    (f := linUV u v) (by rwa [linUV_det])
  have hm : Measurable (linUV u v) := (LinearMap.continuous_of_finiteDimensional _).measurable
  rw [linUV_det] at h1
  have h2 : ∫⁻ x, G x ∂(Measure.map (linUV u v) volume) = ∫⁻ z, G (linUV u v z) :=
    lintegral_map hG hm
  rw [h1, lintegral_smul_measure, smul_eq_mul] at h2
  have h3 := (Complex.volume_preserving_equiv_real_prod.symm).lintegral_comp (hG.comp hm)
  simp only [Function.comp_def] at h3
  rw [h2, ← h3, Measure.volume_eq_prod, lintegral_prod]
  · refine lintegral_congr fun a ↦ lintegral_congr fun b ↦ ?_
    rw [linUV_apply]
    simp [Complex.measurableEquivRealProd]
  · exact ((hG.comp hm).comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable

private theorem lintegral_inv_one_add_sq {R : ℝ} (hR : 0 < R) (a : ℝ) :
    ∫⁻ b : ℝ, ENNReal.ofReal ((1 + (2 * Real.pi * ((a - b) / R)) ^ 2)⁻¹) =
      ENNReal.ofReal (R / 2) := by
  have hc : 2 * Real.pi / R ≠ 0 := by positivity
  have h0 : Integrable fun b : ℝ ↦ (1 + (2 * Real.pi / R * b) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_mul_left' hc
  have h1 := lintegral_sub_left_eq_self (μ := volume)
    (fun b : ℝ ↦ ENNReal.ofReal ((1 + (2 * Real.pi / R * b) ^ 2)⁻¹)) a
  calc _ = ∫⁻ b : ℝ, ENNReal.ofReal ((1 + (2 * Real.pi / R * (a - b)) ^ 2)⁻¹) := by
        refine lintegral_congr fun b ↦ ?_
        congr 4
        ring
    _ = _ := by
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal h0
        (Filter.Eventually.of_forall fun b ↦ by positivity)]
      congr 1
      rw [Measure.integral_comp_mul_left (fun b : ℝ ↦ (1 + b ^ 2)⁻¹), integral_univ_inv_one_add_sq,
        smul_eq_mul, abs_of_pos (by positivity)]
      field_simp

/-- The constant in the localized one-dimensional weight integral. -/
private def jc (B : ℝ) : ℝ := 2 * (1 + (2 * Real.pi * B) ^ 2) * (1 / 2 + 2 * B)

private theorem lintegral_Icc_wt_le {R L B Y : ℝ} (hR : 0 < R) (hL : 1 ≤ L) (hB : 0 ≤ B)
    (hY : 0 ≤ Y)
    (hYB : Y ≤ B * (L * R)) (a : ℝ) :
    ∫⁻ b in Icc (-Y) Y, ENNReal.ofReal ((1 + (2 * Real.pi * ((a - b) / R)) ^ 2)⁻¹) ≤
      ENNReal.ofReal (jc B * R) * ENNReal.ofReal ((1 + (2 * Real.pi * (a / (L * R))) ^ 2)⁻¹) := by
  have hL0 : 0 < L := by linarith
  set q := (1 + (2 * Real.pi * (a / (L * R))) ^ 2)⁻¹ with hq
  have hq0 : 0 < q := by positivity
  set c := 2 * (1 + (2 * Real.pi * B) ^ 2) with hc
  have hc0 : 0 < c := by positivity
  have hpt (b : ℝ) (hb : b ∈ Icc (-Y) Y) : (1 + (2 * Real.pi * ((a - b) / R)) ^ 2)⁻¹ ≤
      c * q * ((1 + (2 * Real.pi * ((a - b) / R)) ^ 2)⁻¹ + (L ^ 2)⁻¹) := by
    set z := 2 * Real.pi * ((a - b) / R) with hz
    set y := 2 * Real.pi * (b / (L * R)) with hy
    have hyB : y ^ 2 ≤ (2 * Real.pi * B) ^ 2 := by
      refine sq_le_sq' ?_ ?_
      · have : -B ≤ b / (L * R) := by rw [le_div_iff₀ (by positivity)]; linarith [hb.1]
        nlinarith [Real.pi_pos]
      · have : b / (L * R) ≤ B := by rw [div_le_iff₀ (by positivity)]; linarith [hb.2]
        nlinarith [Real.pi_pos]
    have haz : 2 * Real.pi * (a / (L * R)) = z / L + y := by
      rw [hz, hy]; field_simp; ring
    have h1 : 1 + (2 * Real.pi * (a / (L * R))) ^ 2 ≤ c * (1 + (z / L) ^ 2) := by
      rw [haz, hc]
      nlinarith [sq_nonneg (z / L - y), sq_nonneg (z / L), mul_nonneg (sq_nonneg (z / L))
        (sq_nonneg (2 * Real.pi * B))]
    have h2 : (1 + (z / L) ^ 2) ≤ (1 + z ^ 2) * ((1 + z ^ 2)⁻¹ + (L ^ 2)⁻¹) := by
      rw [mul_add, mul_inv_cancel₀ (by positivity), div_pow, div_eq_mul_inv]
      have : 0 ≤ (L ^ 2)⁻¹ := by positivity
      nlinarith
    have h3 : 1 ≤ c * q * (1 + (z / L) ^ 2) := by
      rw [mul_assoc, mul_left_comm, hq, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
      exact h1
    have hz1 : 0 < 1 + z ^ 2 := by positivity
    rw [inv_le_iff_one_le_mul₀ hz1]
    calc (1 : ℝ) ≤ c * q * (1 + (z / L) ^ 2) := h3
      _ ≤ c * q * ((1 + z ^ 2) * ((1 + z ^ 2)⁻¹ + (L ^ 2)⁻¹)) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∫⁻ b in Icc (-Y) Y, ENNReal.ofReal (c * q) *
        (ENNReal.ofReal ((1 + (2 * Real.pi * ((a - b) / R)) ^ 2)⁻¹) +
          ENNReal.ofReal ((L ^ 2)⁻¹)) := by
        refine setLIntegral_mono' measurableSet_Icc fun b hb ↦ ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt b hb)
    _ ≤ ENNReal.ofReal (c * q) * (ENNReal.ofReal (R / 2) + ENNReal.ofReal (2 * B * R)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const]
        gcongr
        · exact (setLIntegral_le_lintegral _ _).trans (lintegral_inv_one_add_sq hR a).le
        · rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [inv_mul_le_iff₀ (by positivity)]
          have : L * R ≤ L ^ 2 * R := by nlinarith [mul_nonneg hL0.le hR.le]
          nlinarith
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by unfold jc; positivity)]
        congr 1
        rw [jc]
        ring

private theorem lintegral_box_wt (R : ℝ) (x : ℂ) (S : Set ℝ) (hS : MeasurableSet S) :
    ∫⁻ y : ℂ, (Complex.re ⁻¹' S ∩ Complex.im ⁻¹' S).indicator (fun y ↦ wt R (x - y)) y =
      (∫⁻ b in S, ENNReal.ofReal ((1 + (2 * Real.pi * ((x.re - b) / R)) ^ 2)⁻¹)) *
      ∫⁻ b in S, ENNReal.ofReal ((1 + (2 * Real.pi * ((x.im - b) / R)) ^ 2)⁻¹) := by
  have hm : Measurable fun y : ℂ ↦
      (Complex.re ⁻¹' S ∩ Complex.im ⁻¹' S).indicator (fun y ↦ wt R (x - y)) y :=
    ((measurable_wt R).comp (by fun_prop)).indicator
      ((Complex.measurable_re hS).inter (Complex.measurable_im hS))
  rw [← (Complex.volume_preserving_equiv_real_prod.symm).lintegral_comp hm,
    ← lintegral_indicator hS, ← lintegral_indicator hS, Measure.volume_eq_prod,
    ← lintegral_prod_mul]
  · refine lintegral_congr fun q ↦ ?_
    by_cases h1 : q.1 ∈ S <;> by_cases h2 : q.2 ∈ S <;>
      simp [Complex.measurableEquivRealProd, h1, h2, wt, indicator]
  · exact (Measurable.indicator (by fun_prop) hS).aemeasurable
  · exact (Measurable.indicator (by fun_prop) hS).aemeasurable

/-- Averaging the weighted norm over a plane of centres. -/
private theorem lintegral_wnorm_le {f : ℂ → ℂ} (hf : Bdd f) (hfi : Integrable f) {R L θ B S : ℝ}
    (hR : 0 < R) (hL : 1 ≤ L) (hθ : 0 < θ) (hB : 0 ≤ B) (hS : 0 ≤ S) (hSB : S ≤ L * R)
    {u v : ℂ} (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) (hdet : θ ≤ |u.re * v.im - v.re * u.im|) :
    ∫⁻ a in Icc (-S) S, ∫⁻ b in Icc (-S) S, wnorm R (fun ξ ↦ chr (a * u + b * v) ξ * f ξ) ≤
      ENNReal.ofReal (θ⁻¹ * (jc (2 * B) * R) ^ 2) * wnorm (L * R) f := by
  have hdet0 : u.re * v.im - v.re * u.im ≠ 0 := fun h ↦ by rw [h, abs_zero] at hdet; linarith
  set Y := 2 * B * S with hY
  have hY0 : 0 ≤ Y := by positivity
  set Bx : Set ℂ := Complex.re ⁻¹' Icc (-Y) Y ∩ Complex.im ⁻¹' Icc (-Y) Y with hBx
  have hBxm : MeasurableSet Bx := (Complex.measurable_re measurableSet_Icc).inter
    (Complex.measurable_im measurableSet_Icc)
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hfi
  have hmain : Measurable fun q : ℂ × ℂ ↦ ‖𝓕 f q.2‖ₑ ^ 2 *
    Bx.indicator (fun y ↦ wt R (q.2 - y)) q.1 := by
    refine ((hcont.measurable.comp measurable_snd).eNorm.pow_const 2).mul ?_
    have h1 : Measurable fun q : ℂ × ℂ ↦ wt R (q.2 - q.1) := (measurable_wt R).comp (by fun_prop)
    have h2 := h1.indicator (measurable_fst hBxm)
    have h3 : (fun q : ℂ × ℂ ↦ Bx.indicator (fun y ↦ wt R (q.2 - y)) q.1) =
        (Prod.fst ⁻¹' Bx).indicator fun q ↦ wt R (q.2 - q.1) := by
      ext q
      by_cases h : q.1 ∈ Bx <;> simp [h]
    rw [h3]
    exact h2
  calc
    _ ≤ ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ x, ‖𝓕 f x‖ₑ ^ 2 *
        Bx.indicator (fun y ↦ wt R (x - y)) (a * u + b * v) := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_mono fun a ↦ ?_
      by_cases ha : a ∈ Icc (-S) S
      swap
      · rw [indicator_of_notMem ha]; exact zero_le
      rw [indicator_of_mem ha, ← lintegral_indicator measurableSet_Icc]
      refine lintegral_mono fun b ↦ ?_
      by_cases hb : b ∈ Icc (-S) S
      swap
      · rw [indicator_of_notMem hb]; exact zero_le
      rw [indicator_of_mem hb, wnorm_chr hf hfi]
      have hmem : (a : ℂ) * u + b * v ∈ Bx := by
        have h1 : ‖(a : ℂ) * u + b * v‖ ≤ Y := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
          have h3 : |a| * ‖u‖ ≤ S * B := mul_le_mul (abs_le.2 ha) hu (norm_nonneg _) hS
          have h4 : |b| * ‖v‖ ≤ S * B := mul_le_mul (abs_le.2 hb) hv (norm_nonneg _) hS
          linarith
        exact ⟨abs_le.1 ((Complex.abs_re_le_norm _).trans h1),
          abs_le.1 ((Complex.abs_im_le_norm _).trans h1)⟩
      simp only [indicator_of_mem hmem]
      exact le_rfl
    _ = ENNReal.ofReal |(u.re * v.im - v.re * u.im)⁻¹| *
        ∫⁻ y, ∫⁻ x, ‖𝓕 f x‖ₑ ^ 2 * Bx.indicator (fun y ↦ wt R (x - y)) y :=
      lintegral_linUV hdet0 (G := fun y ↦ ∫⁻ x, ‖𝓕 f x‖ₑ ^ 2 *
        Bx.indicator (fun y ↦ wt R (x - y)) y) hmain.lintegral_prod_right'
    _ = ENNReal.ofReal |(u.re * v.im - v.re * u.im)⁻¹| *
        ∫⁻ x, ‖𝓕 f x‖ₑ ^ 2 * ∫⁻ y, Bx.indicator (fun y ↦ wt R (x - y)) y := by
      rw [lintegral_lintegral_swap hmain.aemeasurable]
      congr 1
      refine lintegral_congr fun x ↦ ?_
      rw [lintegral_const_mul' _ _ (by simp)]
    _ ≤ ENNReal.ofReal θ⁻¹ * ∫⁻ x, ‖𝓕 f x‖ₑ ^ 2 *
        (ENNReal.ofReal ((jc (2 * B) * R) ^ 2) * wt (L * R) x) := by
      gcongr with x
      · rw [abs_inv]
        exact inv_anti₀ hθ hdet
      · rw [hBx, lintegral_box_wt R x _ measurableSet_Icc]
        have hYL : Y ≤ 2 * B * (L * R) := by rw [hY]; gcongr
        refine (mul_le_mul' (lintegral_Icc_wt_le hR hL (by positivity) hY0 hYL x.re)
          (lintegral_Icc_wt_le hR hL (by positivity) hY0 hYL x.im)).trans (le_of_eq ?_)
        rw [wt, ENNReal.ofReal_pow (by unfold jc; positivity)]
        ring
    _ = _ := by
      rw [wnorm_eq hf hfi, ENNReal.ofReal_mul (by positivity), mul_assoc]
      congr 1
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x ↦ ?_
      ring

/-- Averaging over the whole plane of centres. -/
private theorem lintegral_wnorm_univ_le {f : ℂ → ℂ} (hf : Bdd f) (hfi : Integrable f) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) {u v : ℂ} (hdet : θ ≤ |u.re * v.im - v.re * u.im|) :
    ∫⁻ a : ℝ, ∫⁻ b : ℝ, wnorm R (fun ξ ↦ chr (a * u + b * v) ξ * f ξ) ≤
      ENNReal.ofReal (θ⁻¹ * R ^ 2) * ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := by
  have hdet0 : u.re * v.im - v.re * u.im ≠ 0 := fun h ↦ by rw [h, abs_zero] at hdet; linarith
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hfi
  have hmain : Measurable fun q : ℂ × ℂ ↦ ‖𝓕 f q.2‖ₑ ^ 2 * wt R (q.2 - q.1) :=
    ((hcont.measurable.comp measurable_snd).eNorm.pow_const 2).mul
      ((measurable_wt R).comp (by fun_prop))
  have hL2 : MemLp f 2 volume := hf.memLp_two hfi
  simp only [wnorm_chr hf hfi]
  rw [lintegral_linUV hdet0 (G := fun y ↦ ∫⁻ x, ‖𝓕 f x‖ₑ ^ 2 * wt R (x - y))
    hmain.lintegral_prod_right', lintegral_lintegral_swap hmain.aemeasurable]
  have hin (x : ℂ) : ∫⁻ y, wt R (x - y) = ENNReal.ofReal (R / 2) * ENNReal.ofReal (R / 2) := by
    have h1 := lintegral_box_wt R x univ MeasurableSet.univ
    simp only [preimage_univ, inter_univ, indicator_univ, Measure.restrict_univ] at h1
    rw [h1, lintegral_inv_one_add_sq hR, lintegral_inv_one_add_sq hR]
  calc _ = ENNReal.ofReal |(u.re * v.im - v.re * u.im)⁻¹| * ∫⁻ x, ‖𝓕 f x‖ₑ ^ 2 *
        (ENNReal.ofReal (R / 2) * ENNReal.ofReal (R / 2)) := by
        congr 1
        refine lintegral_congr fun x ↦ ?_
        rw [lintegral_const_mul' _ _ (by simp), hin]
    _ ≤ ENNReal.ofReal θ⁻¹ * (ENNReal.ofReal (R ^ 2) * ∫⁻ ξ, ‖f ξ‖ₑ ^ 2) := by
        gcongr
        · rw [abs_inv]
          exact inv_anti₀ hθ hdet
        · rw [lintegral_mul_const' _ _ (by finiteness), plancherel hfi hL2, mul_comm]
          gcongr
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- Phases whose Hessian is close to the identity on the ball of radius four. -/
private structure Adm (φ : ℂ → ℝ) (p : ℂ → ℂ) (P : ℂ → ℂ →L[ℝ] ℂ) : Prop where
  cont : Continuous φ
  pm : Measurable p
  Pm : ∀ v, Measurable fun ξ ↦ P ξ v
  Pc : ContinuousOn P {ξ | ‖ξ‖ < 4}
  dφ : ∀ ξ, ‖ξ‖ < 4 → HasFDerivAt φ (innerSL ℝ (p ξ)) ξ
  dp : ∀ ξ, ‖ξ‖ < 4 → HasFDerivAt p (P ξ) ξ
  hP : ∀ ξ, ‖ξ‖ < 4 → ‖P ξ - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 100
  h0 : p 0 = 0

/-- Smooth cutoff data on the line. -/
private structure Kap (κ κ' : ℝ → ℝ) (C₀ : ℝ) : Prop where
  one_le : 1 ≤ C₀
  d : ∀ x, HasDerivAt κ (κ' x) x
  d' : Measurable κ'
  d2 : ∀ x, HasDerivAt κ (κ' x) x
  b : ∀ x, |κ x| ≤ 1
  b' : ∀ x, |κ' x| ≤ C₀
  one : ∀ x, |x| ≤ 1 → κ x = 1
  z : ∀ x, 2 ≤ |x| → κ x = 0
  z' : ∀ x, 2 ≤ |x| → κ' x = 0

private theorem exists_kap : ∃ κ κ' : ℝ → ℝ, ∃ C₀ : ℝ, Kap κ κ' C₀ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hc : HasCompactSupport (deriv b) := b.hasCompactSupport.deriv
  have hcont : Continuous (deriv b) := (b.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hcont
  have hz (x : ℝ) (hx : 2 ≤ |x|) : b x = 0 := b.zero_of_le_dist (by simpa using hx)
  refine ⟨b, deriv b, max 1 C, le_max_left _ _, fun x ↦ ?_, hcont.measurable, fun x ↦ ?_,
    fun x ↦ ?_, fun x ↦ (hC x).trans (le_max_right _ _), fun x hx ↦ ?_, hz, fun x hx ↦ ?_⟩
  · exact ((b.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
  · exact ((b.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
  · rw [abs_of_nonneg b.nonneg]; exact b.le_one
  · exact b.one_of_mem_closedBall (by simpa using hx)
  · have hmin : IsLocalMin b x := by
      refine Filter.Eventually.of_forall fun y ↦ ?_
      rw [hz x hx]
      exact b.nonneg
    exact hmin.deriv_eq_zero

/-- The unimodular function `exp (-2π i h)`. -/
private def ch (h : ℝ) : ℂ := (Real.fourierChar (-h) : ℂ)

private theorem norm_ch (h : ℝ) : ‖ch h‖ = 1 := Circle.norm_coe _

private theorem ch_add (a b : ℝ) : ch (a + b) = ch a * ch b := by
  rw [ch, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]; rfl

private theorem continuous_ch : Continuous ch := by unfold ch; fun_prop

private theorem ch_eq (h : ℝ) : ch h = Complex.exp (((-2 * Real.pi * h : ℝ) : ℂ) * Complex.I) := by
  rw [ch, Real.fourierChar_apply]
  congr 2
  push_cast
  ring

private theorem hasDerivAt_ch {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun s ↦ ch (g s)) (-(2 * Real.pi * g' : ℝ) * Complex.I * ch (g x)) x := by
  have h1 : HasDerivAt (fun s ↦ ((-2 * Real.pi * g s : ℝ) : ℂ) * Complex.I)
      (((-2 * Real.pi * g' : ℝ) : ℂ) * Complex.I) x :=
    (HasDerivAt.ofReal_comp (hg.const_mul (-2 * Real.pi))).mul_const Complex.I
  have h2 := h1.cexp
  simp only [ch_eq]
  refine h2.congr_deriv ?_
  push_cast
  ring

/-- The phase of the extension operator at height `t` and horizontal position `-q`. -/
private def Hp (φ : ℂ → ℝ) (t : ℝ) (q ξ : ℂ) : ℝ := t * φ ξ - ⟪q, ξ⟫

private theorem Hp_add (φ : ℂ → ℝ) (t t' : ℝ) (q q' ξ : ℂ) :
    Hp φ (t + t') (q + q') ξ = Hp φ t q ξ + Hp φ t' q' ξ := by
  simp only [Hp, inner_add_left]; ring

section mult
variable {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ}

private theorem Adm.hasDerivAt_Hp (hA : Adm φ p P) {ξ : ℂ} (hξ : ‖ξ‖ < 4) (t : ℝ) (q e : ℂ) :
    HasDerivAt (fun s : ℝ ↦ Hp φ t q (ξ + s * e)) ⟪t * p ξ - q, e⟫ 0 := by
  have hl : HasDerivAt (fun s : ℝ ↦ ξ + (s : ℂ) * e) e 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const e).const_add ξ
    simpa using this
  have h1 : HasDerivAt (fun s : ℝ ↦ φ (ξ + s * e)) ⟪p ξ, e⟫ 0 := by
    exact (hA.dφ ξ hξ).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h2 : HasDerivAt (fun s : ℝ ↦ ⟪q, ξ + s * e⟫) ⟪q, e⟫ 0 := by
    exact (innerSL ℝ q).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  refine ((h1.const_mul t).sub h2).congr_deriv ?_
  rw [inner_sub_left, ← Complex.real_smul, real_inner_smul_left]

private theorem Adm.hasDerivAt_p (hA : Adm φ p P) {ξ : ℂ} (hξ : ‖ξ‖ < 4) (e : ℂ) :
    HasDerivAt (fun s : ℝ ↦ p (ξ + s * e)) (P ξ e) 0 := by
  have hl : HasDerivAt (fun s : ℝ ↦ ξ + (s : ℂ) * e) e 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const e).const_add ξ
    simpa using this
  exact (hA.dp ξ hξ).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)

private theorem Adm.norm_P_le (hA : Adm φ p P) {ξ : ℂ} (hξ : ‖ξ‖ < 4) (e : ℂ) :
    ‖P ξ e‖ ≤ 101 / 100 * ‖e‖ := by
  have h1 : P ξ e = (P ξ - ContinuousLinearMap.id ℝ ℂ) e + e := by simp
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  have := (P ξ - ContinuousLinearMap.id ℝ ℂ).le_of_opNorm_le (hA.hP ξ hξ) e
  linarith

/-- The closed coordinate square of half side `r` centred at `c`. -/
private def box (c : ℂ) (r : ℝ) : Set ℂ := {ξ | |(ξ - c).re| ≤ r ∧ |(ξ - c).im| ≤ r}

private theorem measurableSet_box (c : ℂ) (r : ℝ) : MeasurableSet (box c r) :=
  (measurableSet_le (f := fun ξ : ℂ ↦ |(ξ - c).re|) (g := fun _ ↦ r)
    (Continuous.measurable (by fun_prop)) measurable_const).inter
    (measurableSet_le (f := fun ξ : ℂ ↦ |(ξ - c).im|) (g := fun _ ↦ r)
      (Continuous.measurable (by fun_prop)) measurable_const)

private theorem box_norm {c ξ : ℂ} {r : ℝ} (h : ξ ∈ box c r) : ‖ξ - c‖ ≤ 2 * r :=
  (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [h.1, h.2])

private theorem volume_box_le (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (box c r) ≤ ENNReal.ofReal (4 * r ^ 2) := by
  have h1 : MeasurePreserving Complex.measurableEquivRealProd :=
    Complex.volume_preserving_equiv_real_prod
  have h2 : box c r = Complex.measurableEquivRealProd ⁻¹'
      (Icc (c.re - r) (c.re + r) ×ˢ Icc (c.im - r) (c.im + r)) := by
    ext ξ
    simp only [box, mem_ofPred_eq, Complex.measurableEquivRealProd, mem_preimage, mem_prod, mem_Icc,
      abs_le, Complex.sub_re, Complex.sub_im]
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩
      exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩
    · rintro ⟨⟨a, b⟩, c, d⟩
      simp at a b c d
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [h2, h1.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

private theorem Adm.exists_mult (hA : Adm φ p P) {κ κ' : ℝ → ℝ} {C₀ : ℝ} (hκ : Kap κ κ' C₀)
    {L R a b t : ℝ} {c q : ℂ} (hL : 2 ≤ L) (hLR : L ≤ R) (hc : ‖c‖ ≤ 3 / 2) (ha : 0 ≤ a)
    (hg : ∀ ξ ∈ box c (2 / L), ‖t * p ξ - q‖ ≤ a * R) (ht : |t| ≤ b * R ^ 2) :
    ∃ m m₁ m₂ m₁₂, Mult m m₁ m₂ m₁₂ R ((C₀ + 7 * a) ^ 2 + 8 * b) (box c (2 / L)) ∧
      ∀ ξ ∈ box c (1 / L), m ξ = ch (Hp φ t q ξ) := by
  have hL0 : 0 < L := by linarith
  have hR0 : 0 < R := by linarith
  have hC₀ := hκ.one_le
  have hb : 0 ≤ b := by
    by_contra h
    have : b * R ^ 2 < 0 := mul_neg_of_neg_of_pos (not_le.1 h) (by positivity)
    linarith [abs_nonneg t]
  let x (ξ : ℂ) : ℝ := L * (ξ - c).re
  let y (ξ : ℂ) : ℝ := L * (ξ - c).im
  let G (ξ : ℂ) : ℂ := t * p ξ - q
  let e (ξ : ℂ) : ℂ := ch (Hp φ t q ξ)
  let T : ℂ := -(2 * Real.pi : ℝ) * Complex.I
  let k0 (ξ : ℂ) : ℂ := κ (x ξ) * κ (y ξ)
  let k1 (ξ : ℂ) : ℂ := L * κ' (x ξ) * κ (y ξ)
  let k2 (ξ : ℂ) : ℂ := κ (x ξ) * (L * κ' (y ξ))
  let k12 (ξ : ℂ) : ℂ := L * κ' (x ξ) * (L * κ' (y ξ))
  let m (ξ : ℂ) : ℂ := k0 ξ * e ξ
  let m₁ (ξ : ℂ) : ℂ := (k1 ξ + k0 ξ * (T * (G ξ).re)) * e ξ
  let m₂ (ξ : ℂ) : ℂ := (k2 ξ + k0 ξ * (T * (G ξ).im)) * e ξ
  let m₁₂ (ξ : ℂ) : ℂ := (k12 ξ + (k1 ξ * (T * (G ξ).im) + k0 ξ * (T * (t * P ξ 1 : ℂ).im)) +
    (k2 ξ + k0 ξ * (T * (G ξ).im)) * (T * (G ξ).re)) * e ξ
  have hκm : Measurable κ := (continuous_iff_continuousAt.2 fun x ↦
    (hκ.d x).continuousAt).measurable
  have hxm : Measurable x := by fun_prop
  have hym : Measurable y := by fun_prop
  have hem : Measurable e := by
    refine continuous_ch.measurable.comp ?_
    exact (hA.cont.measurable.const_mul t).sub (by fun_prop)
  have hGm : Measurable G := (hA.pm.const_mul _).sub_const _
  have c0 : Measurable fun ξ ↦ ((κ (x ξ) : ℝ) : ℂ) := Complex.measurable_ofReal.comp (hκm.comp hxm)
  have c0' : Measurable fun ξ ↦ ((κ (y ξ) : ℝ) : ℂ) := Complex.measurable_ofReal.comp (hκm.comp hym)
  have c1 : Measurable fun ξ ↦ ((κ' (x ξ) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (hκ.d'.comp hxm)
  have c1' : Measurable fun ξ ↦ ((κ' (y ξ) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (hκ.d'.comp hym)
  have hk0 : Measurable k0 := c0.mul c0'
  have hk1 : Measurable k1 := (c1.const_mul _).mul c0'
  have hk2 : Measurable k2 := c0.mul (c1'.const_mul _)
  have hk12 : Measurable k12 := (c1.const_mul _).mul (c1'.const_mul _)
  have hGr : Measurable fun ξ ↦ T * ((G ξ).re : ℂ) :=
    (Complex.measurable_ofReal.comp (Complex.measurable_re.comp hGm)).const_mul _
  have hGi : Measurable fun ξ ↦ T * ((G ξ).im : ℂ) :=
    (Complex.measurable_ofReal.comp (Complex.measurable_im.comp hGm)).const_mul _
  have hPi : Measurable fun ξ ↦ T * (((t * P ξ 1 : ℂ).im : ℝ) : ℂ) :=
    (Complex.measurable_ofReal.comp (Complex.measurable_im.comp
      ((hA.Pm 1).const_mul _))).const_mul _
  -- outside the square all cutoffs vanish
  have hout (ξ : ℂ) (hξ : 2 ≤ |x ξ| ∨ 2 ≤ |y ξ|) : k0 ξ = 0 ∧ k1 ξ = 0 ∧ k2 ξ = 0 ∧ k12 ξ = 0 := by
    rcases hξ with h | h <;> simp [k0, k1, k2, k12, hκ.z _ h, hκ.z' _ h]
  have hbox (ξ : ℂ) (hξ : ξ ∉ box c (2 / L)) : 2 ≤ |x ξ| ∨ 2 ≤ |y ξ| := by
    by_contra h
    push Not at h
    refine hξ ⟨?_, ?_⟩
    · rw [le_div_iff₀ hL0, mul_comm]
      have := h.1.le
      simp only [x, abs_mul, abs_of_pos hL0] at this
      exact this
    · rw [le_div_iff₀ hL0, mul_comm]
      have := h.2.le
      simp only [y, abs_mul, abs_of_pos hL0] at this
      exact this
  have hin4 (ξ : ℂ) (hξ : ξ ∈ box c (2 / L)) : ‖ξ‖ < 4 := by
    have h1 := box_norm hξ
    have h2 : ‖ξ‖ ≤ ‖ξ - c‖ + ‖c‖ := by simpa using norm_add_le (ξ - c) c
    have h3 : 2 / L ≤ 1 := by rw [div_le_one hL0]; exact hL
    linarith
  -- derivatives of the elementary factors
  have hx1 (ξ : ℂ) : HasDerivAt (fun s : ℝ ↦ x (ξ + s * 1)) L 0 := by
    have : (fun s : ℝ ↦ x (ξ + s * 1)) = fun s ↦ x ξ + L * s := by ext s; simp [x]; ring
    rw [this]; simpa using ((hasDerivAt_id (0 : ℝ)).const_mul L).const_add (x ξ)
  have hy1 (ξ : ℂ) (s : ℝ) : y (ξ + s * 1) = y ξ := by simp [y]
  have hyI (ξ : ℂ) : HasDerivAt (fun s : ℝ ↦ y (ξ + s * Complex.I)) L 0 := by
    have : (fun s : ℝ ↦ y (ξ + s * Complex.I)) = fun s ↦ y ξ + L * s := by ext s; simp [y]; ring
    rw [this]; simpa using ((hasDerivAt_id (0 : ℝ)).const_mul L).const_add (y ξ)
  have hxI (ξ : ℂ) (s : ℝ) : x (ξ + s * Complex.I) = x ξ := by simp [x]
  have dκ {g : ℝ → ℝ} (hg : HasDerivAt g L 0) :
      HasDerivAt (fun s ↦ ((κ (g s) : ℝ) : ℂ)) (L * κ' (g 0)) 0 := by
    have := HasDerivAt.ofReal_comp ((hκ.d (g 0)).comp 0 hg)
    refine this.congr_deriv ?_
    push_cast; ring
  have dk0 (ξ : ℂ) : HasDerivAt (fun s : ℝ ↦ k0 (ξ + s * 1)) (k1 ξ) 0 := by
    have := (dκ (hx1 ξ)).mul_const ((κ (y ξ) : ℝ) : ℂ)
    simp only [k0, hy1]
    simpa [k1] using this
  have dk0I (ξ : ℂ) : HasDerivAt (fun s : ℝ ↦ k0 (ξ + s * Complex.I)) (k2 ξ) 0 := by
    have := (dκ (hyI ξ)).const_mul ((κ (x ξ) : ℝ) : ℂ)
    simp only [k0, hxI]
    simpa [k2] using this
  have dk2 (ξ : ℂ) : HasDerivAt (fun s : ℝ ↦ k2 (ξ + s * 1)) (k12 ξ) 0 := by
    have := (dκ (hx1 ξ)).mul_const ((L : ℂ) * (κ' (y ξ) : ℝ))
    simp only [k2, hy1]
    simpa [k12] using this
  have de (ξ : ℂ) (hξ : ‖ξ‖ < 4) (v : ℂ) :
      HasDerivAt (fun s : ℝ ↦ e (ξ + s * v)) (T * ⟪G ξ, v⟫ * e ξ) 0 := by
    have := hasDerivAt_ch (hA.hasDerivAt_Hp hξ t q v)
    refine this.congr_deriv ?_
    simp only [T, e, G, Complex.ofReal_zero, zero_mul, add_zero]
    push_cast; ring
  have hG1 (ξ : ℂ) : ⟪G ξ, (1 : ℂ)⟫ = (G ξ).re := by simp [Complex.inner]
  have hGI (ξ : ℂ) : ⟪G ξ, Complex.I⟫ = (G ξ).im := by simp [Complex.inner]
  have hzero (ξ : ℂ) (hξ : ¬ ‖ξ‖ < 4) (v : ℂ) :
      ∀ᶠ s : ℝ in nhds 0, 2 ≤ |x (ξ + s * v)| ∨ 2 ≤ |y (ξ + s * v)| := by
    have h1 : 2 < |x ξ| ∨ 2 < |y ξ| := by
      by_contra h
      push Not at h
      refine hξ (hin4 ξ ⟨?_, ?_⟩)
      · rw [le_div_iff₀ hL0, mul_comm]
        have := h.1
        simp only [x, abs_mul, abs_of_pos hL0] at this
        exact this
      · rw [le_div_iff₀ hL0, mul_comm]
        have := h.2
        simp only [y, abs_mul, abs_of_pos hL0] at this
        exact this
    have hcx : Continuous fun s : ℝ ↦ |x (ξ + s * v)| := by fun_prop
    have hcy : Continuous fun s : ℝ ↦ |y (ξ + s * v)| := by fun_prop
    rcases h1 with h | h
    · filter_upwards [hcx.continuousAt.eventually_const_lt (u := 2) (by simpa using h)] with s hs
      exact Or.inl hs.le
    · filter_upwards [hcy.continuousAt.eventually_const_lt (u := 2) (by simpa using h)] with s hs
      exact Or.inr hs.le
  have hzero0 (ξ : ℂ) (hξ : ¬ ‖ξ‖ < 4) : 2 ≤ |x ξ| ∨ 2 ≤ |y ξ| := by
    have := (hzero ξ hξ 0).self_of_nhds
    simpa using this
  -- norm bounds
  have nT : ‖T‖ ≤ 7 := by
    have h1 : ‖T‖ = 2 * Real.pi := by simp [T, abs_of_pos Real.pi_pos]
    rw [h1]
    linarith [Real.pi_lt_d2]
  have ne1 (ξ : ℂ) : ‖e ξ‖ = 1 := norm_ch _
  have nκ (r : ℝ) : ‖((κ r : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact hκ.b r
  have nκ' (r : ℝ) : ‖(L : ℂ) * ((κ' r : ℝ) : ℂ)‖ ≤ C₀ * R := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hL0.le, mul_comm]
    exact mul_le_mul (hκ.b' r) hLR hL0.le (by linarith)
  have hCR : 0 ≤ C₀ * R := by positivity
  have nk0 (ξ : ℂ) : ‖k0 ξ‖ ≤ 1 := by
    simp only [k0, norm_mul]
    exact mul_le_one_real (nκ _) (norm_nonneg _) (nκ _)
  have nk1 (ξ : ℂ) : ‖k1 ξ‖ ≤ C₀ * R := by
    simp only [k1]; rw [norm_mul]
    exact (mul_le_mul (nκ' _) (nκ _) (norm_nonneg _) hCR).trans (mul_one _).le
  have nk2 (ξ : ℂ) : ‖k2 ξ‖ ≤ C₀ * R := by
    simp only [k2]; rw [norm_mul]
    exact (mul_le_mul (nκ _) (nκ' _) (norm_nonneg _) zero_le_one).trans (one_mul _).le
  have nk12 (ξ : ℂ) : ‖k12 ξ‖ ≤ (C₀ * R) * (C₀ * R) := by
    simp only [k12]; rw [norm_mul]
    exact mul_le_mul (nκ' _) (nκ' _) (norm_nonneg _) hCR
  have haR : 0 ≤ 7 * (a * R) := by positivity
  have nG (ξ : ℂ) (hξ : ξ ∈ box c (2 / L)) : ‖T * ((G ξ).re : ℂ)‖ ≤ 7 * (a * R) ∧
      ‖T * ((G ξ).im : ℂ)‖ ≤ 7 * (a * R) := by
    rw [norm_mul T, norm_mul T, Complex.norm_real, Complex.norm_real]
    exact ⟨mul_le_mul nT ((Complex.abs_re_le_norm _).trans (hg ξ hξ)) (norm_nonneg _) (by norm_num),
      mul_le_mul nT ((Complex.abs_im_le_norm _).trans (hg ξ hξ)) (norm_nonneg _) (by norm_num)⟩
  have nP (ξ : ℂ) (hξ : ξ ∈ box c (2 / L)) :
      ‖T * (((t * P ξ 1 : ℂ).im : ℝ) : ℂ)‖ ≤ 8 * b * R ^ 2 := by
    rw [norm_mul, Complex.norm_real]
    have h1 : ‖(t * P ξ 1 : ℂ).im‖ ≤ b * R ^ 2 * (101 / 100) := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_real]
      refine mul_le_mul ht ?_ (norm_nonneg _) (by positivity)
      simpa using hA.norm_P_le (hin4 ξ hξ) 1
    calc _ ≤ 7 * (b * R ^ 2 * (101 / 100)) := mul_le_mul nT h1 (norm_nonneg _) (by norm_num)
      _ ≤ _ := by nlinarith [mul_nonneg hb (sq_nonneg R)]
  set S := (C₀ + 7 * a) with hS
  have hS1 : 1 ≤ S := by linarith
  have hC1 : 1 ≤ S ^ 2 + 8 * b := by nlinarith
  have hCS : S ≤ S ^ 2 + 8 * b := by nlinarith
  refine ⟨m, m₁, m₂, m₁₂, ⟨?_, ?_, ?_, hk0.mul hem, (hk1.add (hk0.mul hGr)).mul hem,
    (hk2.add (hk0.mul hGi)).mul hem, ((hk12.add ((hk1.mul hGi).add (hk0.mul hPi))).add
      ((hk2.add (hk0.mul hGi)).mul hGr)).mul hem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro ξ
    by_cases hξ : ‖ξ‖ < 4
    · refine ((dk0 ξ).mul (de ξ hξ 1)).congr_deriv ?_
      simp only [m₁, hG1, Complex.ofReal_zero, zero_mul, add_zero]
      ring
    · have h1 := (hout ξ (hzero0 ξ hξ))
      have h2 : m₁ ξ = 0 := by simp [m₁, h1.1, h1.2.1]
      rw [h2]
      refine (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hzero ξ hξ 1] with s hs
      simp only [m, (hout _ hs).1, zero_mul]
  · intro ξ
    by_cases hξ : ‖ξ‖ < 4
    · refine ((dk0I ξ).mul (de ξ hξ Complex.I)).congr_deriv ?_
      simp only [m₂, hGI, Complex.ofReal_zero, zero_mul, add_zero]
      ring
    · have h1 := (hout ξ (hzero0 ξ hξ))
      have h2 : m₂ ξ = 0 := by simp [m₂, h1.1, h1.2.2.1]
      rw [h2]
      refine (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hzero ξ hξ Complex.I] with s hs
      simp only [m, (hout _ hs).1, zero_mul]
  · intro ξ
    by_cases hξ : ‖ξ‖ < 4
    · have h3 : HasDerivAt (fun s : ℝ ↦ T * ((G (ξ + s * 1)).im : ℂ))
          (T * (((t * P ξ 1 : ℂ).im : ℝ) : ℂ)) 0 := by
        have h4 := ((hA.hasDerivAt_p hξ 1).const_mul (t : ℂ)).sub_const q
        have h5 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4)
        exact (HasDerivAt.ofReal_comp h5).const_mul T
      refine (((dk2 ξ).add ((dk0 ξ).mul h3)).mul (de ξ hξ 1)).congr_deriv ?_
      simp only [m₁₂, hG1, Complex.ofReal_zero, zero_mul, add_zero, Pi.add_apply, Pi.mul_apply]
      ring
    · have h1 := (hout ξ (hzero0 ξ hξ))
      have h2 : m₁₂ ξ = 0 := by simp [m₁₂, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]
      rw [h2]
      refine (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hzero ξ hξ 1] with s hs
      simp only [m₂, (hout _ hs).1, (hout _ hs).2.2.1, zero_mul, add_zero]
  · intro ξ
    simp only [m]
    rw [norm_mul, ne1, mul_one]
    exact (nk0 ξ).trans hC1
  · intro ξ
    by_cases hξ : ξ ∈ box c (2 / L)
    · simp only [m₁]
      rw [norm_mul, ne1, mul_one]
      calc _ ≤ C₀ * R + 1 * (7 * (a * R)) := (norm_add_le _ _).trans (add_le_add (nk1 ξ)
            (by rw [norm_mul]; exact mul_le_mul (nk0 ξ) (nG ξ hξ).1 (norm_nonneg _) zero_le_one))
        _ = S * R := by rw [hS]; ring
        _ ≤ _ := by gcongr
    · have h1 := hout ξ (hbox ξ hξ)
      simp only [m₁, h1.1, h1.2.1, zero_mul, add_zero, norm_zero]
      positivity
  · intro ξ
    by_cases hξ : ξ ∈ box c (2 / L)
    · simp only [m₂]
      rw [norm_mul, ne1, mul_one]
      calc _ ≤ C₀ * R + 1 * (7 * (a * R)) := (norm_add_le _ _).trans (add_le_add (nk2 ξ)
            (by rw [norm_mul]; exact mul_le_mul (nk0 ξ) (nG ξ hξ).2 (norm_nonneg _) zero_le_one))
        _ = S * R := by rw [hS]; ring
        _ ≤ _ := by gcongr
    · have h1 := hout ξ (hbox ξ hξ)
      simp only [m₂, h1.1, h1.2.2.1, zero_mul, add_zero, norm_zero]
      positivity
  · intro ξ
    by_cases hξ : ξ ∈ box c (2 / L)
    · simp only [m₁₂]
      rw [norm_mul, ne1, mul_one]
      have b1 : ‖k1 ξ * (T * ((G ξ).im : ℂ))‖ ≤ C₀ * R * (7 * (a * R)) := by
        rw [norm_mul]; exact mul_le_mul (nk1 ξ) (nG ξ hξ).2 (norm_nonneg _) hCR
      have b2 : ‖k0 ξ * (T * (((t * P ξ 1 : ℂ).im : ℝ) : ℂ))‖ ≤ 1 * (8 * b * R ^ 2) := by
        rw [norm_mul]; exact mul_le_mul (nk0 ξ) (nP ξ hξ) (norm_nonneg _) zero_le_one
      have b3 : ‖k2 ξ + k0 ξ * (T * ((G ξ).im : ℂ))‖ ≤ C₀ * R + 1 * (7 * (a * R)) :=
        (norm_add_le _ _).trans (add_le_add (nk2 ξ)
          (by rw [norm_mul]; exact mul_le_mul (nk0 ξ) (nG ξ hξ).2 (norm_nonneg _) zero_le_one))
      have b4 : ‖(k2 ξ + k0 ξ * (T * ((G ξ).im : ℂ))) * (T * ((G ξ).re : ℂ))‖ ≤
          (C₀ * R + 1 * (7 * (a * R))) * (7 * (a * R)) := by
        rw [norm_mul]; exact mul_le_mul b3 (nG ξ hξ).1 (norm_nonneg _) (by positivity)
      calc _ ≤ (C₀ * R) * (C₀ * R) + (C₀ * R * (7 * (a * R)) + 1 * (8 * b * R ^ 2)) +
            (C₀ * R + 1 * (7 * (a * R))) * (7 * (a * R)) :=
            (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (nk12 ξ)
              ((norm_add_le _ _).trans (add_le_add b1 b2)))) b4)
        _ = _ := by rw [hS]; ring
    · have h1 := hout ξ (hbox ξ hξ)
      simp only [m₁₂, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, zero_mul, add_zero, norm_zero]
      positivity
  · intro ξ hξ
    simp [m, (hout ξ (hbox ξ hξ)).1]
  · intro ξ hξ
    have h1 := hout ξ (hbox ξ hξ)
    simp [m₁, h1.1, h1.2.1]
  · intro ξ hξ
    have h1 := hout ξ (hbox ξ hξ)
    simp [m₂, h1.1, h1.2.2.1]
  · intro ξ hξ
    have h1 := hout ξ (hbox ξ hξ)
    simp [m₁₂, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]
  · intro ξ hξ
    have h1 : |x ξ| ≤ 1 := by
      simp only [x, abs_mul, abs_of_pos hL0]
      have := hξ.1
      rwa [le_div_iff₀ hL0, mul_comm] at this
    have h2 : |y ξ| ≤ 1 := by
      simp only [y, abs_mul, abs_of_pos hL0]
      have := hξ.2
      rwa [le_div_iff₀ hL0, mul_comm] at this
    simp [m, k0, e, hκ.one _ h1, hκ.one _ h2]

end mult

/-- The extension operator over the graph of `φ`. -/
private def Ex (φ : ℂ → ℝ) (f : ℂ → ℂ) (y : ℂ × ℝ) : ℂ := 𝓕 (fun ξ ↦ ch (y.2 * φ ξ) * f ξ) y.1

/-- The square of the localized `L²` norm of the extension centred at `(-y.1, y.2)` in extension
coordinates (see `Yn_eq`). -/
private def Yn (φ : ℂ → ℝ) (R : ℝ) (f : ℂ → ℂ) (y : ℂ × ℝ) : ℝ≥0∞ :=
  wnorm R (fun ξ ↦ ch (Hp φ y.2 y.1 ξ) * f ξ)

/-- The square integral of a density. -/
private def Nf (f : ℂ → ℂ) : ℝ≥0∞ := ∫⁻ ξ, ‖f ξ‖ₑ ^ 2

/-- A bounded density supported in a small square with centre near the unit square. -/
private structure Cp (f : ℂ → ℂ) (c : ℂ) (l : ℝ) : Prop where
  bdd : Bdd f
  hc : ‖c‖ ≤ 3 / 2
  hl : 2 ≤ l
  supp : ∀ ξ, ξ ∉ box c (1 / l) → f ξ = 0

private theorem Bdd.integrable_of_supp {f : ℂ → ℂ} (hf : Bdd f) {D : Set ℂ} (hD : MeasurableSet D)
    (hD' : volume D ≠ ⊤) (h : ∀ ξ, ξ ∉ D → f ξ = 0) : Integrable f := by
  obtain ⟨M, hM⟩ := hf.bdd
  have h1 : Integrable (D.indicator fun _ ↦ M) :=
    (integrable_indicator_iff hD).2 (integrableOn_const hD')
  refine h1.mono' hf.meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ D
  · rw [indicator_of_mem hξ]; exact hM ξ
  · rw [indicator_of_notMem hξ, h ξ hξ, norm_zero]

private theorem volume_box_ne_top (c : ℂ) {r : ℝ} (hr : 0 ≤ r) : volume (box c r) ≠ ⊤ :=
  ((volume_box_le c hr).trans_lt ENNReal.ofReal_lt_top).ne

private theorem Cp.integrable {f : ℂ → ℂ} {c : ℂ} {l : ℝ} (h : Cp f c l) : Integrable f :=
  h.bdd.integrable_of_supp (measurableSet_box _ _)
    (volume_box_ne_top _ (by have := h.hl; positivity)) h.supp

private theorem Bdd.ch_mul {f : ℂ → ℂ} (hf : Bdd f) {g : ℂ → ℝ} (hg : Measurable g) :
    Bdd fun ξ ↦ ch (g ξ) * f ξ :=
  Bdd.mul ⟨continuous_ch.measurable.comp hg, 1, fun _ ↦ (norm_ch _).le⟩ hf

private theorem Cp.ch_mul {f : ℂ → ℂ} {c : ℂ} {l : ℝ} (h : Cp f c l) {g : ℂ → ℝ}
    (hg : Measurable g) :
    Cp (fun ξ ↦ ch (g ξ) * f ξ) c l :=
  ⟨h.bdd.ch_mul hg, h.hc, h.hl, fun ξ hξ ↦ by rw [h.supp ξ hξ, mul_zero]⟩

private theorem Nf_ch_mul (f : ℂ → ℂ) (g : ℂ → ℝ) : Nf (fun ξ ↦ ch (g ξ) * f ξ) = Nf f := by
  refine lintegral_congr fun ξ ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_ch, one_mul]

private theorem measurable_Hp {φ : ℂ → ℝ} (hφ : Continuous φ) (t : ℝ) (q : ℂ) : Measurable
    (Hp φ t q) := by
  unfold Hp
  exact Continuous.measurable (by fun_prop)

private theorem chr_neg_eq (q ξ : ℂ) : chr (-q) ξ = ch (-⟪q, ξ⟫) := by
  rw [chr, ch, inner_neg_right, real_inner_comm]

private theorem ch_Hp (φ : ℂ → ℝ) (t : ℝ) (q ξ : ℂ) :
    ch (Hp φ t q ξ) = chr (-q) ξ * ch (t * φ ξ) := by
  rw [chr_neg_eq, ← ch_add, Hp]
  congr 1
  ring

private theorem Ex_neg_eq (φ : ℂ → ℝ) (f : ℂ → ℂ) (y : ℂ × ℝ) :
    Ex φ f (-y.1, y.2) = ∫ ξ, ch (Hp φ y.2 y.1 ξ) * f ξ := by
  rw [Ex, Real.fourier_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  rw [ch_Hp, ← mul_assoc]
  rfl

private theorem Ex_eq (φ : ℂ → ℝ) (f : ℂ → ℂ) (y : ℂ × ℝ) :
    Ex φ f y = ∫ ξ, ch (y.2 * φ ξ + ⟪y.1, ξ⟫) * f ξ := by
  have h := Ex_neg_eq φ f (-y.1, y.2)
  simp only [neg_neg] at h
  rw [show y = (y.1, y.2) from rfl, h]
  simp only [Hp, inner_neg_left, sub_neg_eq_add]

private theorem measurable_Ex {φ : ℂ → ℝ} (hφ : Continuous φ) {f : ℂ → ℂ} (hf : Measurable f) :
    Measurable (Ex φ f) := by
  have h : Ex φ f = fun y ↦ ∫ ξ, ch (y.2 * φ ξ + ⟪y.1, ξ⟫) * f ξ := funext fun y ↦ Ex_eq φ f y
  rw [h]
  have h1 : Continuous fun q : (ℂ × ℝ) × ℂ ↦ ch (q.1.2 * φ q.2 + ⟪q.1.1, q.2⟫) :=
    continuous_ch.comp (by fun_prop)
  have h2 := (h1.measurable.mul (hf.comp measurable_snd)).stronglyMeasurable
  exact h2.integral_prod_right'.measurable

private theorem Yn_eq {φ : ℂ → ℝ} (hφ : Continuous φ) {f : ℂ → ℂ} (hf : Bdd f) (hfi : Integrable f)
    (R : ℝ) (y : ℂ × ℝ) : Yn φ R f y = ∫⁻ x, ‖Ex φ f (x, y.2)‖ₑ ^ 2 * wt R (x + y.1) := by
  have hm : Measurable fun ξ ↦ y.2 * φ ξ := (hφ.measurable.const_mul _)
  have hi : Integrable fun ξ ↦ ch (y.2 * φ ξ) * f ξ :=
    hfi.norm.mono' (hf.ch_mul hm).meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ by
      rw [norm_mul, norm_ch, one_mul])
  have h := wnorm_chr (hf.ch_mul hm) hi R (-y.1)
  simp only [sub_neg_eq_add] at h
  have h2 : (fun ξ ↦ ch (Hp φ y.2 y.1 ξ) * f ξ) =
      fun ξ ↦ chr (-y.1) ξ * (ch (y.2 * φ ξ) * f ξ) := by
    ext ξ
    rw [ch_Hp, mul_assoc]
  rw [Yn, h2, h]
  rfl

private theorem measurable_Yn {φ : ℂ → ℝ} (hφ : Continuous φ) {f : ℂ → ℂ} (hf : Bdd f)
    (hfi : Integrable f) (R : ℝ) : Measurable (Yn φ R f) := by
  have h : Yn φ R f = fun y ↦ ∫⁻ x, ‖Ex φ f (x, y.2)‖ₑ ^ 2 * wt R (x + y.1) :=
    funext fun y ↦ Yn_eq hφ hf hfi R y
  rw [h]
  have h1 : Measurable fun q : (ℂ × ℝ) × ℂ ↦ ‖Ex φ f (q.2, q.1.2)‖ₑ ^ 2 * wt R (q.2 + q.1.1) := by
    refine Measurable.mul (((measurable_Ex hφ hf.meas).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).eNorm.pow_const 2) ?_
    exact (measurable_wt R).comp (measurable_snd.add (measurable_fst.comp measurable_fst))
  exact h1.lintegral_prod_right'

private theorem Adm.norm_p_sub_le {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ} (hA : Adm φ p P)
    {a b : ℂ}
    (ha : ‖a‖ < 4) (hb : ‖b‖ < 4) : ‖p b - p a - (b - a)‖ ≤ 1 / 100 * ‖b - a‖ := by
  have hconv : Convex ℝ {ξ : ℂ | ‖ξ‖ < 4} := by
    have := convex_ball (0 : ℂ) 4
    simpa [Metric.ball, dist_zero_right] using this
  have h := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun ξ ↦ p ξ - ξ)
    (f' := fun ξ ↦ P ξ - ContinuousLinearMap.id ℝ ℂ) (C := 1 / 100) (x := a) (y := b)
    (fun ξ hξ ↦ ((hA.dp ξ hξ).sub (hasFDerivAt_id ξ)).hasFDerivWithinAt) (fun ξ hξ ↦ hA.hP ξ hξ) ha
      hb
  refine le_trans (le_of_eq ?_) h
  congr 1
  ring

private theorem Adm.norm_p_sub_le' {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ} (hA : Adm φ p P)
    {a b : ℂ}
    (ha : ‖a‖ < 4) (hb : ‖b‖ < 4) : ‖p b - p a‖ ≤ 101 / 100 * ‖b - a‖ := by
  have h1 := hA.norm_p_sub_le ha hb
  have h2 := norm_add_le (p b - p a - (b - a)) (b - a)
  rw [sub_add_cancel] at h2
  linarith

/-- Moving the centre along the normal direction of the cap costs a bounded factor. -/
private theorem exists_Yn_move : ∃ K : ℝ, 1 ≤ K ∧ ∀ {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ},
    Adm φ p P → ∀ {f : ℂ → ℂ} {c : ℂ} {l R : ℝ}, Cp f c l → l ≤ R →
      (∀ (y : ℂ × ℝ) (s : ℝ), |s| ≤ l * R / 5 →
        Yn φ R f (y.1 + s * p c, y.2 + s) ≤ ENNReal.ofReal K * Yn φ R f y) ∧
      ∀ y : ℂ × ℝ, ‖Ex φ f (-y.1, y.2)‖ₑ ^ 2 ≤ ENNReal.ofReal K * Yn φ R f y := by
  obtain ⟨κ, κ', C₀, hκ⟩ := exists_kap
  have hC₀ := hκ.one_le
  set C := (C₀ + 7 * 1) ^ 2 + 8 * 1 with hC
  have hC1 : 1 ≤ C := by nlinarith
  refine ⟨16 * C ^ 2 * 4, by nlinarith, ?_⟩
  intro φ p P hA f c l R hf hlR
  have hl := hf.hl
  have hl0 : 0 < l := by linarith
  have hR0 : 0 < R := by linarith
  have h2l : 2 / l ≤ 1 := by rw [div_le_one hl0]; exact hl
  have hin4 (ξ : ℂ) (hξ : ξ ∈ box c (2 / l)) : ‖ξ‖ < 4 := by
    have h1 := box_norm hξ
    have h2 : ‖ξ‖ ≤ ‖ξ - c‖ + ‖c‖ := by simpa using norm_add_le (ξ - c) c
    linarith [hf.hc]
  have hc4 : ‖c‖ < 4 := by linarith [hf.hc]
  constructor
  · intro y s hs
    have hg : ∀ ξ ∈ box c (2 / l), ‖s * p ξ - s * p c‖ ≤ 1 * R := by
      intro ξ hξ
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hA.norm_p_sub_le' hc4 (hin4 ξ hξ)
      have h2 := box_norm hξ
      calc |s| * ‖p ξ - p c‖ ≤ (l * R / 5) * (101 / 100 * (2 * (2 / l))) := by
            gcongr
            exact h1.trans (by gcongr)
        _ = 404 / 500 * R := by field_simp; ring
        _ ≤ 1 * R := by linarith
    have hs' : |s| ≤ 1 * R ^ 2 := by nlinarith
    obtain ⟨m, m₁, m₂, m₁₂, hm, hm1⟩ := hA.exists_mult hκ hl hlR hf.hc zero_le_one hg hs'
    have h1 := hm.wnorm_le hR0 (hf.bdd.ch_mul (measurable_Hp hA.cont y.2 y.1))
    have h2 : (fun ξ ↦ m ξ * (ch (Hp φ y.2 y.1 ξ) * f ξ)) =
        fun ξ ↦ ch (Hp φ (y.2 + s) (y.1 + s * p c) ξ) * f ξ := by
      ext ξ
      by_cases hξ : ξ ∈ box c (1 / l)
      · rw [hm1 ξ hξ, Hp_add, ch_add]; ring
      · rw [hf.supp ξ hξ]; simp
    rw [h2] at h1
    refine h1.trans ?_
    rw [Yn]
    have h3 : 16 * C ^ 2 ≤ 16 * C ^ 2 * 4 := by nlinarith [sq_nonneg C]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h3) _
  · intro y
    have hg : ∀ ξ ∈ box c (2 / l), ‖(0 : ℝ) * p ξ - 0‖ ≤ 1 * R := by
      intro ξ hξ
      simpa using hR0.le
    have h0 : |(0 : ℝ)| ≤ 1 * R ^ 2 := by rw [abs_zero]; positivity
    obtain ⟨m, m₁, m₂, m₁₂, hm, hm1⟩ := hA.exists_mult hκ hl hlR hf.hc zero_le_one hg h0
    have h1 := hm.enorm_integral_le hR0 (measurableSet_box _ _)
      (volume_box_ne_top c (by positivity)) (hf.bdd.ch_mul (measurable_Hp hA.cont y.2 y.1))
    have h2 : (fun ξ ↦ m ξ * (ch (Hp φ y.2 y.1 ξ) * f ξ)) =
        fun ξ ↦ ch (Hp φ y.2 y.1 ξ) * f ξ := by
      ext ξ
      by_cases hξ : ξ ∈ box c (1 / l)
      · rw [hm1 ξ hξ]; simp [Hp, ch]
      · rw [hf.supp ξ hξ]; simp
    rw [h2, ← Ex_neg_eq] at h1
    refine h1.trans ?_
    rw [Yn]
    refine mul_le_mul_left ?_ _
    rw [ENNReal.ofReal_mul (p := 16 * C ^ 2) (by positivity)]
    refine mul_le_mul_right ?_ _
    refine (volume_box_le c (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have : (2 / l) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h2l
    linarith

/-- The product of the three localized norms. -/
private def Pn (φ : ℂ → ℝ) (R : ℝ) (f₁ f₂ f₃ : ℂ → ℂ) (y : ℂ × ℝ) : ℝ≥0∞ :=
  rt (Yn φ R f₁ y) * rt (Yn φ R f₂ y) * rt (Yn φ R f₃ y)

/-- The planar determinant. -/
private def dt (u v : ℂ) : ℝ := u.re * v.im - v.re * u.im

private theorem measurable_rt : Measurable rt := by unfold rt; fun_prop

/-- Fixed-height average of `Yn` over two horizontal directions `u, v` with `|dt u v| ≥ θ`. -/
private theorem lintegral_Yn_plane_le {φ : ℂ → ℝ} (hφ : Continuous φ) {f : ℂ → ℂ} (hf : Bdd f)
    (hfi : Integrable f) {R L θ S : ℝ} (hR : 0 < R) (hL : 1 ≤ L) (hθ : 0 < θ) (hS : 0 ≤ S)
    (hSL : S ≤ L * R) {u v : ℂ} (hu : ‖u‖ ≤ 4) (hv : ‖v‖ ≤ 4) (hd : θ ≤ |dt u v|) (y : ℂ × ℝ) :
    ∫⁻ a in Icc (-S) S, ∫⁻ b in Icc (-S) S, Yn φ R f (y.1 + (a * u + b * v), y.2) ≤
      ENNReal.ofReal (θ⁻¹ * (jc (2 * 4) * R) ^ 2) * Yn φ (L * R) f y := by
  have hm := measurable_Hp hφ y.2 y.1
  have hb := hf.ch_mul hm
  have hi : Integrable fun ξ ↦ ch (Hp φ y.2 y.1 ξ) * f ξ :=
    hfi.norm.mono' hb.meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ by
      rw [norm_mul, norm_ch, one_mul])
  have h := lintegral_wnorm_le hb hi hR hL hθ (by norm_num : (0 : ℝ) ≤ 4) hS hSL (u := -u) (v := -v)
    (by rwa [norm_neg]) (by rwa [norm_neg]) (by simpa [dt] using hd)
  refine le_trans (le_of_eq ?_) h
  refine lintegral_congr fun a ↦ lintegral_congr fun b ↦ ?_
  rw [Yn]
  congr 1
  ext ξ
  simp only
  rw [← mul_assoc, show (a : ℂ) * -u + b * -v = -(a * u + b * v) by ring, chr_neg_eq, ← ch_add]
  congr 2
  simp only [Hp, inner_add_left]
  ring

/-- Loomis–Whitney over a parallelepiped spanned by the normals. -/
private theorem exists_Pn_cube : ∃ K : ℝ, 1 ≤ K ∧ ∀ {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ},
    Adm φ p P → ∀ {f₁ f₂ f₃ : ℂ → ℂ} {c₁ c₂ c₃ : ℂ} {l R L θ : ℝ}, Cp f₁ c₁ l → Cp f₂ c₂ l →
      Cp f₃ c₃ l → l ≤ R → 1 ≤ L → 15 * L ≤ l → 0 < θ → θ ≤ 1 → ‖p c₂ - p c₁‖ ≤ 4 →
      ‖p c₃ - p c₁‖ ≤ 4 → ‖p c₃ - p c₂‖ ≤ 4 → θ ≤ |dt (p c₂ - p c₁) (p c₃ - p c₁)| →
      ∀ y : ℂ × ℝ, ∫⁻ a in Icc (-(L * R)) (L * R), ∫⁻ b in Icc (-(L * R)) (L * R),
        ∫⁻ c in Icc (-(L * R)) (L * R),
          Pn φ R f₁ f₂ f₃ (y + (a * p c₁ + b * p c₂ + c * p c₃, a + b + c)) ≤
        ENNReal.ofReal (K * θ⁻¹ ^ 2 * R ^ 3) * Pn φ (L * R) f₁ f₂ f₃ y := by
  obtain ⟨K, hK1, hK⟩ := exists_Yn_move
  have hj : 1 ≤ jc (2 * 4) := by
    unfold jc
    nlinarith [sq_nonneg (2 * Real.pi * (2 * 4))]
  refine ⟨K ^ 2 * jc (2 * 4) ^ 3, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1)
    (one_le_pow₀ hj), ?_⟩
  intro φ p P hA f₁ f₂ f₃ c₁ c₂ c₃ l R L θ h₁ h₂ h₃ hlR hL hLl hθ hθ1 n21 n31 n32 hd y
  have hl0 : 0 < l := by linarith
  have hR0 : 0 < R := by linarith
  have hLR : 0 < L * R := by positivity
  set S := L * R with hS
  have hd2 : θ ≤ |dt (p c₁ - p c₂) (p c₃ - p c₂)| := by
    refine hd.trans (le_of_eq ?_)
    rw [← abs_neg]
    congr 1
    simp only [dt, Complex.sub_re, Complex.sub_im]; ring
  have hd3 : θ ≤ |dt (p c₁ - p c₃) (p c₂ - p c₃)| := by
    refine hd.trans (le_of_eq ?_)
    congr 1
    simp only [dt, Complex.sub_re, Complex.sub_im]; ring
  have hmv {a b c : ℝ} (ha : a ∈ Icc (-S) S) (hb : b ∈ Icc (-S) S) (hc : c ∈ Icc (-S) S) :
      |a + b + c| ≤ l * R / 5 := by
    have h1 : 3 * S ≤ l * R / 5 := by rw [hS]; nlinarith
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]
  let F₁ (b c : ℝ) : ℝ≥0∞ := ENNReal.ofReal K *
    Yn φ R f₁ (y.1 + (b * (p c₂ - p c₁) + c * (p c₃ - p c₁)), y.2)
  let F₂ (a c : ℝ) : ℝ≥0∞ := ENNReal.ofReal K *
    Yn φ R f₂ (y.1 + (a * (p c₁ - p c₂) + c * (p c₃ - p c₂)), y.2)
  let F₃ (a b : ℝ) : ℝ≥0∞ := ENNReal.ofReal K *
    Yn φ R f₃ (y.1 + (a * (p c₁ - p c₃) + b * (p c₂ - p c₃)), y.2)
  have hmeas {f : ℂ → ℂ} {c : ℂ} (h : Cp f c l) (u v : ℂ) : Measurable (Function.uncurry
      fun b c : ℝ ↦ ENNReal.ofReal K * Yn φ R f (y.1 + (b * u + c * v), y.2)) := by
    refine ((measurable_Yn hA.cont h.bdd h.integrable R).comp ?_).const_mul _
    exact Continuous.measurable (by fun_prop)
  have hLW := loomis_whitney (volume.restrict (Icc (-S) S)) (hmeas h₁ (p c₂ - p c₁) (p c₃ - p c₁))
    (hmeas h₂ (p c₁ - p c₂) (p c₃ - p c₂)) (hmeas h₃ (p c₁ - p c₃) (p c₂ - p c₃))
  have hpl {f : ℂ → ℂ} {c : ℂ} (h : Cp f c l) {u v : ℂ} (hu : ‖u‖ ≤ 4) (hv : ‖v‖ ≤ 4)
      (hd : θ ≤ |dt u v|) : ∫⁻ b in Icc (-S) S, ∫⁻ c in Icc (-S) S,
        ENNReal.ofReal K * Yn φ R f (y.1 + (b * u + c * v), y.2) ≤
      ENNReal.ofReal (K * (θ⁻¹ * (jc (2 * 4) * R) ^ 2)) * Yn φ S f y := by
    have h1 := lintegral_Yn_plane_le hA.cont h.bdd h.integrable hR0 hL hθ hLR.le le_rfl hu hv hd y
    have hm := (measurable_Yn hA.cont h.bdd h.integrable R).comp
      (Continuous.measurable (by fun_prop : Continuous fun q : ℝ × ℝ ↦
        (y.1 + ((q.1 : ℂ) * u + (q.2 : ℂ) * v), y.2)))
    calc _ = ENNReal.ofReal K * ∫⁻ b in Icc (-S) S, ∫⁻ c in Icc (-S) S,
          Yn φ R f (y.1 + (b * u + c * v), y.2) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun b ↦ ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (by linarith), mul_assoc]
          gcongr
  calc
    _ ≤ ∫⁻ a in Icc (-S) S, ∫⁻ b in Icc (-S) S, ∫⁻ c in Icc (-S) S,
        rt (F₁ b c) * rt (F₂ a c) * rt (F₃ a b) := by
      refine setLIntegral_mono' measurableSet_Icc fun a ha ↦ ?_
      refine setLIntegral_mono' measurableSet_Icc fun b hb ↦ ?_
      refine setLIntegral_mono' measurableSet_Icc fun c hc ↦ ?_
      have hs := hmv ha hb hc
      rw [Pn]
      gcongr ?_ * ?_ * ?_
      · refine rt_mono (le_trans (le_of_eq ?_) ((hK hA h₁ hlR).1
          (y.1 + (b * (p c₂ - p c₁) + c * (p c₃ - p c₁)), y.2) (a + b + c) hs))
        congr 1
        refine Prod.ext ?_ rfl
        simp only [Prod.fst_add]
        push_cast; ring
      · refine rt_mono (le_trans (le_of_eq ?_) ((hK hA h₂ hlR).1
          (y.1 + (a * (p c₁ - p c₂) + c * (p c₃ - p c₂)), y.2) (a + b + c) hs))
        congr 1
        refine Prod.ext ?_ rfl
        simp only [Prod.fst_add]
        push_cast; ring
      · refine rt_mono (le_trans (le_of_eq ?_) ((hK hA h₃ hlR).1
          (y.1 + (a * (p c₁ - p c₃) + b * (p c₂ - p c₃)), y.2) (a + b + c) hs))
        congr 1
        refine Prod.ext ?_ rfl
        simp only [Prod.fst_add]
        push_cast; ring
    _ ≤ _ := hLW
    _ ≤ rt (ENNReal.ofReal (K * (θ⁻¹ * (jc (2 * 4) * R) ^ 2)) * Yn φ S f₁ y) *
        rt (ENNReal.ofReal (K * (θ⁻¹ * (jc (2 * 4) * R) ^ 2)) * Yn φ S f₂ y) *
        rt (ENNReal.ofReal (K * (θ⁻¹ * (jc (2 * 4) * R) ^ 2)) * Yn φ S f₃ y) := by
      gcongr ?_ * ?_ * ?_
      · exact rt_mono (hpl h₁ n21 n31 hd)
      · exact rt_mono (hpl h₂ (by rwa [norm_sub_rev]) n32 hd2)
      · exact rt_mono (hpl h₃ (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev]) hd3)
    _ = rt (ENNReal.ofReal (K * (θ⁻¹ * (jc (2 * 4) * R) ^ 2))) ^ 3 * Pn φ S f₁ f₂ f₃ y := by
      rw [rt_mul, rt_mul, rt_mul, Pn]; ring
    _ ≤ _ := by
      gcongr
      have ht : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ).2 hθ1
      have hx0 : 0 ≤ K * θ⁻¹ * (jc (2 * 4) * R) := by positivity
      have hr : rt (ENNReal.ofReal (K * (θ⁻¹ * (jc (2 * 4) * R) ^ 2))) =
          ENNReal.ofReal (Real.sqrt (K * θ⁻¹) * (jc (2 * 4) * R)) := by
        rw [rt, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
          ← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      rw [hr, ← ENNReal.ofReal_pow (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hq : 1 ≤ K * θ⁻¹ := one_le_mul_of_one_le_of_one_le hK1 ht
      have h3 : Real.sqrt (K * θ⁻¹) ^ 3 ≤ (K * θ⁻¹) ^ 2 := by
        have h4 : 1 ≤ Real.sqrt (K * θ⁻¹) := Real.one_le_sqrt.2 hq
        have h5 : (K * θ⁻¹) ^ 2 = Real.sqrt (K * θ⁻¹) ^ 4 := by
          rw [show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
        rw [h5]
        exact pow_le_pow_right₀ h4 (by norm_num)
      calc _ = Real.sqrt (K * θ⁻¹) ^ 3 * (jc (2 * 4) * R) ^ 3 := by ring
        _ ≤ (K * θ⁻¹) ^ 2 * (jc (2 * 4) * R) ^ 3 := by gcongr
        _ = _ := by ring

/-- The set of space-time points of height at most `X`. -/
private def slab (X : ℝ) : Set (ℂ × ℝ) := {y | |y.2| ≤ X}

private theorem measurableSet_slab (X : ℝ) : MeasurableSet (slab X) :=
  measurableSet_le (f := fun y : ℂ × ℝ ↦ |y.2|) (g := fun _ ↦ X)
    (Continuous.measurable (by fun_prop)) measurable_const

private theorem slab_mono {X X' : ℝ} (h : X ≤ X') : slab X ⊆ slab X' := fun _ hy ↦ le_trans hy h

private theorem lintegral_slab {F : ℂ × ℝ → ℝ≥0∞} (hF : Measurable F) (X : ℝ) :
    ∫⁻ y in slab X, F y = ∫⁻ t in Icc (-X) X, ∫⁻ q, F (q, t) := by
  have h : slab X = (univ : Set ℂ) ×ˢ Icc (-X) X := by
    ext y
    simp [slab, abs_le]
  rw [h, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod_symm _ hF.aemeasurable]

private theorem measurable_Pn {φ : ℂ → ℝ} (hφ : Continuous φ) {f₁ f₂ f₃ : ℂ → ℂ} {c₁ c₂ c₃ : ℂ}
    {l : ℝ}
    (h₁ : Cp f₁ c₁ l) (h₂ : Cp f₂ c₂ l) (h₃ : Cp f₃ c₃ l) (R : ℝ) :
    Measurable (Pn φ R f₁ f₂ f₃) := by
  have h (f : ℂ → ℂ) (c : ℂ) (h : Cp f c l) : Measurable fun y ↦ rt (Yn φ R f y) :=
    measurable_rt.comp (measurable_Yn hφ h.bdd h.integrable R)
  exact ((h _ _ h₁).mul (h _ _ h₂)).mul (h _ _ h₃)

/-- The normalized trilinear quantity at scale `R`. -/
private def Jn (φ : ℂ → ℝ) (R : ℝ) (f₁ f₂ f₃ : ℂ → ℂ) (X : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (R ^ 3)⁻¹ * ∫⁻ y in slab X, Pn φ R f₁ f₂ f₃ y

private theorem isAddRightInvariant_prod : (volume : Measure (ℂ × ℝ)).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

private theorem Jn_mono (φ : ℂ → ℝ) (R : ℝ) (f₁ f₂ f₃ : ℂ → ℂ) {X X' : ℝ} (h : X ≤ X') :
    Jn φ R f₁ f₂ f₃ X ≤ Jn φ R f₁ f₂ f₃ X' :=
  mul_le_mul_right (lintegral_mono_set (slab_mono h)) _

/-- One step of the induction on scales. -/
private theorem exists_Jn_step : ∃ K : ℝ, 1 ≤ K ∧ ∀ {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ},
    Adm φ p P → ∀ {f₁ f₂ f₃ : ℂ → ℂ} {c₁ c₂ c₃ : ℂ} {l R L θ : ℝ}, Cp f₁ c₁ l → Cp f₂ c₂ l →
      Cp f₃ c₃ l → l ≤ R → 1 ≤ L → 15 * L ≤ l → 0 < θ → θ ≤ 1 → ‖p c₂ - p c₁‖ ≤ 4 →
      ‖p c₃ - p c₁‖ ≤ 4 → ‖p c₃ - p c₂‖ ≤ 4 → θ ≤ |dt (p c₂ - p c₁) (p c₃ - p c₁)| →
      ∀ X : ℝ, Jn φ R f₁ f₂ f₃ X ≤
        ENNReal.ofReal (K * θ⁻¹ ^ 2) * Jn φ (L * R) f₁ f₂ f₃ (X + 3 * (L * R)) := by
  obtain ⟨K, hK1, hK⟩ := exists_Pn_cube
  refine ⟨K, hK1, ?_⟩
  intro φ p P hA f₁ f₂ f₃ c₁ c₂ c₃ l R L θ h₁ h₂ h₃ hlR hL hLl hθ hθ1 n21 n31 n32 hd X
  have hR0 : 0 < R := by linarith
  have := isAddRightInvariant_prod
  set S := L * R with hS
  have hS0 : 0 < S := by positivity
  have hcube := hK hA h₁ h₂ h₃ hlR hL hLl hθ hθ1 n21 n31 n32 hd
  have hF := measurable_Pn hA.cont h₁ h₂ h₃ R
  set F := Pn φ R f₁ f₂ f₃ with hFdef
  set μ : Measure ℝ := volume.restrict (Icc (-S) S) with hμ
  set ν : Measure (ℝ × ℝ × ℝ) := μ.prod (μ.prod μ) with hν
  let w (z : ℝ × ℝ × ℝ) : ℂ × ℝ :=
    ((z.1 : ℂ) * p c₁ + (z.2.1 : ℂ) * p c₂ + (z.2.2 : ℂ) * p c₃, z.1 + z.2.1 + z.2.2)
  have hw : Measurable w := Continuous.measurable (by fun_prop)
  have hνu : ν univ = ENNReal.ofReal (8 * S ^ 3) := by
    have h1 : μ univ = ENNReal.ofReal (2 * S) := by
      rw [hμ, Measure.restrict_apply_univ, Real.volume_Icc]; congr 1; ring
    rw [hν, ← univ_prod_univ, Measure.prod_prod, ← univ_prod_univ, Measure.prod_prod, h1,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hνs : ∀ᵐ z ∂ν, |z.1 + z.2.1 + z.2.2| ≤ 3 * S := by
    have h1 : ν = (volume.prod (volume.prod volume)).restrict
        (Icc (-S) S ×ˢ (Icc (-S) S ×ˢ Icc (-S) S)) := by
      rw [hν, hμ, Measure.prod_restrict, Measure.prod_restrict]
    rw [h1]
    refine (ae_restrict_mem (measurableSet_Icc.prod
      (measurableSet_Icc.prod measurableSet_Icc))).mono
      fun z hz ↦ ?_
    obtain ⟨a, b, c⟩ := hz
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  have hsh (z : ℝ × ℝ × ℝ) (hz : |z.1 + z.2.1 + z.2.2| ≤ 3 * S) :
      ∫⁻ y in slab X, F y ≤ ∫⁻ y in slab (X + 3 * S), F (y + w z) := by
    rw [← lintegral_indicator (measurableSet_slab _), ← lintegral_indicator (measurableSet_slab _),
      ← lintegral_add_right_eq_self (μ := volume) ((slab X).indicator F) (w z)]
    refine lintegral_mono fun y ↦ ?_
    by_cases hy : y + w z ∈ slab X
    · have hy' : y ∈ slab (X + 3 * S) := by
        have h1 : |y.2 + (z.1 + z.2.1 + z.2.2)| ≤ X := hy
        have h2 : y.2 = y.2 + (z.1 + z.2.1 + z.2.2) - (z.1 + z.2.1 + z.2.2) := by ring
        change |y.2| ≤ _
        rw [h2]
        exact (abs_sub _ _).trans (add_le_add h1 hz)
      rw [indicator_of_mem hy, indicator_of_mem hy']
    · rw [indicator_of_notMem hy]; exact zero_le
  have hFw : Measurable (Function.uncurry fun (z : ℝ × ℝ × ℝ) (y : ℂ × ℝ) ↦ F (y + w z)) :=
    hF.comp (measurable_snd.add (hw.comp measurable_fst))
  have key : ENNReal.ofReal (8 * S ^ 3) * ∫⁻ y in slab X, F y ≤
      ENNReal.ofReal (K * θ⁻¹ ^ 2 * R ^ 3) * ∫⁻ y in slab (X + 3 * S), Pn φ S f₁ f₂ f₃ y := by
    calc _ = ∫⁻ _z, (∫⁻ y in slab X, F y) ∂ν := by rw [lintegral_const, hνu, mul_comm]
      _ ≤ ∫⁻ z, (∫⁻ y in slab (X + 3 * S), F (y + w z)) ∂ν := lintegral_mono_ae (hνs.mono hsh)
      _ = ∫⁻ y in slab (X + 3 * S), (∫⁻ z, F (y + w z) ∂ν) :=
          lintegral_lintegral_swap hFw.aemeasurable
      _ ≤ ∫⁻ y in slab (X + 3 * S), ENNReal.ofReal (K * θ⁻¹ ^ 2 * R ^ 3) * Pn φ S f₁ f₂ f₃ y := by
        refine lintegral_mono fun y ↦ le_trans (le_of_eq ?_) (hcube y)
        have hm1 : Measurable fun z ↦ F (y + w z) := hF.comp (measurable_const.add hw)
        rw [hν, lintegral_prod _ hm1.aemeasurable]
        refine lintegral_congr fun a ↦ ?_
        exact lintegral_prod _ (hm1.comp measurable_prodMk_left).aemeasurable
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hk2 : ENNReal.ofReal (8 * S ^ 3) * (ENNReal.ofReal (S ^ 3)⁻¹ * ENNReal.ofReal (R ^ 3)⁻¹) =
      ENNReal.ofReal 8 * ENNReal.ofReal (R ^ 3)⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hk3 : ENNReal.ofReal (K * θ⁻¹ ^ 2 * R ^ 3) *
      (ENNReal.ofReal (S ^ 3)⁻¹ * ENNReal.ofReal (R ^ 3)⁻¹) =
      ENNReal.ofReal (K * θ⁻¹ ^ 2) * ENNReal.ofReal (S ^ 3)⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  calc Jn φ R f₁ f₂ f₃ X = 1 * ENNReal.ofReal (R ^ 3)⁻¹ * ∫⁻ y in slab X, F y := by rw [one_mul, Jn]
    _ ≤ ENNReal.ofReal 8 * ENNReal.ofReal (R ^ 3)⁻¹ * ∫⁻ y in slab X, F y := by
      gcongr; norm_num
    _ = ENNReal.ofReal (S ^ 3)⁻¹ * ENNReal.ofReal (R ^ 3)⁻¹ *
        (ENNReal.ofReal (8 * S ^ 3) * ∫⁻ y in slab X, F y) := by rw [← hk2]; ring
    _ ≤ ENNReal.ofReal (S ^ 3)⁻¹ * ENNReal.ofReal (R ^ 3)⁻¹ *
        (ENNReal.ofReal (K * θ⁻¹ ^ 2 * R ^ 3) *
        ∫⁻ y in slab (X + 3 * S), Pn φ S f₁ f₂ f₃ y) := by gcongr
    _ = _ := by rw [Jn, ← mul_assoc (ENNReal.ofReal (K * θ⁻¹ ^ 2)), ← hk3]; ring

private theorem lintegral_Yn_le {φ : ℂ → ℝ} (hφ : Continuous φ) {f : ℂ → ℂ} (hf : Bdd f)
    (hfi : Integrable f) {R : ℝ} (hR : 0 < R) (t : ℝ) :
    ∫⁻ q, Yn φ R f (q, t) ≤ ENNReal.ofReal (R ^ 2) * Nf f := by
  have hg : Measurable fun ξ ↦ t * φ ξ := hφ.measurable.const_mul _
  have hb := hf.ch_mul hg
  have hi : Integrable fun ξ ↦ ch (t * φ ξ) * f ξ :=
    hfi.norm.mono' hb.meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ by
      rw [norm_mul, norm_ch, one_mul])
  have hm : Measurable fun q ↦ Yn φ R f (q, t) :=
    (measurable_Yn hφ hf hfi R).comp (measurable_id.prodMk measurable_const)
  have h1 := lintegral_linUV (u := 1) (v := Complex.I) (by simp) hm
  have h2 := lintegral_wnorm_univ_le hb hi hR one_pos (u := -1) (v := -Complex.I) (by simp)
  simp only [Complex.one_re, Complex.I_im, Complex.I_re, Complex.one_im, mul_one, mul_zero,
    sub_zero,
    inv_one, abs_one, ENNReal.ofReal_one, one_mul] at h1
  rw [← h1]
  have h3 := Nf_ch_mul f fun ξ ↦ t * φ ξ
  rw [Nf] at h3
  rw [h3, inv_one, one_mul] at h2
  refine le_trans (le_of_eq ?_) h2
  refine lintegral_congr fun a ↦ lintegral_congr fun b ↦ ?_
  rw [Yn]
  congr 1
  ext ξ
  simp only
  rw [ch_Hp, mul_assoc]
  congr 2
  ring

private theorem Yn_le_Nf {φ : ℂ → ℝ} (hφ : Continuous φ) {f : ℂ → ℂ} (hf : Bdd f) (R : ℝ)
    (y : ℂ × ℝ) :
    Yn φ R f y ≤ Nf f := by
  rw [← Nf_ch_mul f (Hp φ y.2 y.1)]
  exact wnorm_le (hf.ch_mul (measurable_Hp hφ _ _)) R

private theorem Jn_le {φ : ℂ → ℝ} (hφ : Continuous φ) {f₁ f₂ f₃ : ℂ → ℂ} {c₁ c₂ c₃ : ℂ} {l : ℝ}
    (h₁ : Cp f₁ c₁ l) (h₂ : Cp f₂ c₂ l) (h₃ : Cp f₃ c₃ l) {R X : ℝ} (hR : 0 < R) (hX : 0 ≤ X) :
    Jn φ R f₁ f₂ f₃ X ≤ ENNReal.ofReal (2 * X / R) * (rt (Nf f₁) * rt (Nf f₂) * rt (Nf f₃)) := by
  have hm {f : ℂ → ℂ} {c : ℂ} (h : Cp f c l) (t : ℝ) : Measurable fun q ↦ Yn φ R f (q, t) :=
    (measurable_Yn hφ h.bdd h.integrable R).comp (measurable_id.prodMk measurable_const)
  have hin (t : ℝ) : ∫⁻ q, Pn φ R f₁ f₂ f₃ (q, t) ≤
      ENNReal.ofReal (R ^ 2) * (rt (Nf f₁) * rt (Nf f₂) * rt (Nf f₃)) := by
    calc _ ≤ ∫⁻ q, rt (Nf f₃) * (rt (Yn φ R f₁ (q, t)) * rt (Yn φ R f₂ (q, t))) := by
          refine lintegral_mono fun q ↦ ?_
          rw [Pn, mul_comm]
          gcongr
          exact rt_mono (Yn_le_Nf hφ h₃.bdd R _)
      _ = rt (Nf f₃) * ∫⁻ q, rt (Yn φ R f₁ (q, t)) * rt (Yn φ R f₂ (q, t)) :=
          lintegral_const_mul _ ((measurable_rt.comp (hm h₁ t)).mul (measurable_rt.comp (hm h₂ t)))
      _ ≤ rt (Nf f₃) * (rt (ENNReal.ofReal (R ^ 2) * Nf f₁) *
          rt (ENNReal.ofReal (R ^ 2) * Nf f₂)) := by
          gcongr
          exact (lintegral_rt_mul_rt_le (hm h₁ t) (hm h₂ t)).trans (mul_le_mul'
            (rt_mono (lintegral_Yn_le hφ h₁.bdd h₁.integrable hR t))
            (rt_mono (lintegral_Yn_le hφ h₂.bdd h₂.integrable hR t)))
      _ = _ := by
          have h := rt_sq (ENNReal.ofReal (R ^ 2))
          rw [rt_mul, rt_mul]
          calc _ = rt (ENNReal.ofReal (R ^ 2)) ^ 2 * (rt (Nf f₁) * rt (Nf f₂) * rt (Nf f₃)) := by
                   ring
            _ = _ := by rw [h]
  rw [Jn, lintegral_slab (measurable_Pn hφ h₁ h₂ h₃ R)]
  calc _ ≤ ENNReal.ofReal (R ^ 3)⁻¹ * ∫⁻ _t in Icc (-X) X,
        ENNReal.ofReal (R ^ 2) * (rt (Nf f₁) * rt (Nf f₂) * rt (Nf f₃)) := by
        gcongr with t
        exact hin t
    _ = _ := by
        have h : ENNReal.ofReal (2 * X / R) =
            ENNReal.ofReal (R ^ 3)⁻¹ * ENNReal.ofReal (X - -X) * ENNReal.ofReal (R ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (by linarith))]
          congr 1
          field_simp
          ring
        rw [setLIntegral_const, Real.volume_Icc, h]
        ring

/-- The local trilinear estimate, with a loss that is a fixed factor per scale. -/
private theorem exists_tri_local : ∃ K : ℝ, 1 ≤ K ∧ ∀ {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ},
    Adm φ p P → ∀ {f₁ f₂ f₃ : ℂ → ℂ} {c₁ c₂ c₃ : ℂ} {l L θ : ℝ}, Cp f₁ c₁ l → Cp f₂ c₂ l →
      Cp f₃ c₃ l → 2 ≤ L → 15 * L ≤ l → 0 < θ → θ ≤ 1 → ‖p c₂ - p c₁‖ ≤ 4 →
      ‖p c₃ - p c₁‖ ≤ 4 → ‖p c₃ - p c₂‖ ≤ 4 → θ ≤ |dt (p c₂ - p c₁) (p c₃ - p c₁)| →
      ∀ k : ℕ, ∫⁻ y in slab (L ^ k), ‖Ex φ f₁ y‖ₑ * ‖Ex φ f₂ y‖ₑ * ‖Ex φ f₃ y‖ₑ ≤
        ENNReal.ofReal (K * l ^ 3 * (K * θ⁻¹ ^ 2) ^ k) *
          (rt (Nf f₁) * rt (Nf f₂) * rt (Nf f₃)) := by
  obtain ⟨K, hK1, hK⟩ := exists_Jn_step
  obtain ⟨K', hK'1, hK'⟩ := exists_Yn_move
  refine ⟨K + 14 * K' ^ 2, by nlinarith, ?_⟩
  intro φ p P hA f₁ f₂ f₃ c₁ c₂ c₃ l L θ h₁ h₂ h₃ hL hLl hθ hθ1 n21 n31 n32 hd k
  have hl0 : 0 < l := by linarith
  have hL0 : 0 < L := by linarith
  set A := K * θ⁻¹ ^ 2 with hAdef
  have hA0 : 0 ≤ A := by positivity
  have hiter (X : ℝ) (k : ℕ) : Jn φ l f₁ f₂ f₃ X ≤
      ENNReal.ofReal (A ^ k) * Jn φ (L ^ k * l) f₁ f₂ f₃ (X + 6 * (L ^ k * l)) := by
    induction k with
    | zero =>
      simp only [pow_zero, ENNReal.ofReal_one, one_mul, Jn]
      gcongr
      exact slab_mono (by linarith)
    | succ k ih =>
      refine ih.trans ?_
      have h1 : l ≤ L ^ k * l := by
        have := one_le_pow₀ (by linarith : 1 ≤ L) (n := k)
        nlinarith
      have h2 := hK hA h₁ h₂ h₃ h1 (by linarith : 1 ≤ L) hLl hθ hθ1 n21 n31 n32 hd
        (X + 6 * (L ^ k * l))
      have h3 : L * (L ^ k * l) = L ^ (k + 1) * l := by ring
      rw [h3] at h2
      calc _ ≤ ENNReal.ofReal (A ^ k) * (ENNReal.ofReal A * Jn φ (L ^ (k + 1) * l) f₁ f₂ f₃
            (X + 6 * (L ^ k * l) + 3 * (L ^ (k + 1) * l))) := by gcongr
        _ ≤ ENNReal.ofReal (A ^ k) * (ENNReal.ofReal A * Jn φ (L ^ (k + 1) * l) f₁ f₂ f₃
            (X + 6 * (L ^ (k + 1) * l))) := by
          refine mul_le_mul_right (mul_le_mul_right (Jn_mono _ _ _ _ _ ?_) _) _
          have : 0 ≤ L ^ k * l := by positivity
          rw [← h3]
          nlinarith
        _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_succ]
  have hLk : 0 < L ^ k := by positivity
  have hR : 0 < L ^ k * l := by positivity
  have hfin : Jn φ l f₁ f₂ f₃ (L ^ k) ≤ ENNReal.ofReal (14 * A ^ k) *
      (rt (Nf f₁) * rt (Nf f₂) * rt (Nf f₃)) := by
    refine (hiter (L ^ k) k).trans ?_
    calc _ ≤ ENNReal.ofReal (A ^ k) * (ENNReal.ofReal (2 * (L ^ k + 6 * (L ^ k * l)) / (L ^ k * l))
             *
          (rt (Nf f₁) * rt (Nf f₂) * rt (Nf f₃))) := by
          gcongr
          exact Jn_le hA.cont h₁ h₂ h₃ hR (by positivity)
      _ ≤ _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm 14]
          gcongr
          rw [div_le_iff₀ hR]
          nlinarith [mul_nonneg hLk.le (by linarith : 0 ≤ l - 1)]
  have hpt (y : ℂ × ℝ) : ‖Ex φ f₁ (-y.1, y.2)‖ₑ * ‖Ex φ f₂ (-y.1, y.2)‖ₑ * ‖Ex φ f₃ (-y.1, y.2)‖ₑ ≤
      ENNReal.ofReal (K' ^ 2) * Pn φ l f₁ f₂ f₃ y := by
    have hsq (a : ℝ≥0∞) : rt (a ^ 2) = a := by
      rw [rt, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; simp
    have h {f : ℂ → ℂ} {c : ℂ} (h : Cp f c l) : ‖Ex φ f (-y.1, y.2)‖ₑ ≤
        rt (ENNReal.ofReal K') * rt (Yn φ l f y) := by
      rw [← rt_mul, ← hsq ‖Ex φ f (-y.1, y.2)‖ₑ]
      exact rt_mono ((hK' hA h le_rfl).2 y)
    calc _ ≤ (rt (ENNReal.ofReal K') * rt (Yn φ l f₁ y)) *
             (rt (ENNReal.ofReal K') * rt (Yn φ l f₂ y)) *
          (rt (ENNReal.ofReal K') * rt (Yn φ l f₃ y)) := by
          gcongr <;> [exact h h₁; exact h h₂; exact h h₃]
      _ = rt (ENNReal.ofReal K') ^ 2 * rt (ENNReal.ofReal K') * Pn φ l f₁ f₂ f₃ y := by
          rw [Pn]; ring
      _ ≤ _ := by
          rw [rt_sq, sq K', ENNReal.ofReal_mul (by linarith)]
          gcongr
          have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal K' := by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hK'1
          calc rt (ENNReal.ofReal K') ≤ ENNReal.ofReal K' ^ (1 : ℝ) :=
                ENNReal.rpow_le_rpow_of_exponent_le h1 (by norm_num)
            _ = _ := ENNReal.rpow_one _
  have hEm {f : ℂ → ℂ} {c : ℂ} (h : Cp f c l) : Measurable fun y ↦ ‖Ex φ f y‖ₑ :=
    (measurable_Ex hA.cont h.bdd.meas).eNorm
  have hEm3 := ((hEm h₁).mul (hEm h₂)).mul (hEm h₃)
  have hrefl : ∫⁻ y in slab (L ^ k), ‖Ex φ f₁ y‖ₑ * ‖Ex φ f₂ y‖ₑ * ‖Ex φ f₃ y‖ₑ =
      ∫⁻ y in slab (L ^ k),
        ‖Ex φ f₁ (-y.1, y.2)‖ₑ * ‖Ex φ f₂ (-y.1, y.2)‖ₑ * ‖Ex φ f₃ (-y.1, y.2)‖ₑ := by
    have hn : Measurable fun y : ℂ × ℝ ↦ (-y.1, y.2) := Continuous.measurable (by fun_prop)
    rw [lintegral_slab (F := fun y ↦ ‖Ex φ f₁ y‖ₑ * ‖Ex φ f₂ y‖ₑ * ‖Ex φ f₃ y‖ₑ) hEm3,
      lintegral_slab (F := fun y ↦ ‖Ex φ f₁ (-y.1, y.2)‖ₑ * ‖Ex φ f₂ (-y.1, y.2)‖ₑ *
        ‖Ex φ f₃ (-y.1, y.2)‖ₑ) (hEm3.comp hn)]
    refine lintegral_congr fun t ↦ ?_
    exact (lintegral_neg_eq_self (μ := volume)
      fun q ↦ ‖Ex φ f₁ (q, t)‖ₑ * ‖Ex φ f₂ (q, t)‖ₑ * ‖Ex φ f₃ (q, t)‖ₑ).symm
  rw [hrefl]
  calc _ ≤ ∫⁻ y in slab (L ^ k), ENNReal.ofReal (K' ^ 2) * Pn φ l f₁ f₂ f₃ y :=
        lintegral_mono fun y ↦ hpt y
    _ = ENNReal.ofReal (K' ^ 2) * (ENNReal.ofReal (l ^ 3) * Jn φ l f₁ f₂ f₃ (L ^ k)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Jn,
          ← mul_assoc (ENNReal.ofReal (l ^ 3)),
          ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one,
          one_mul]
    _ ≤ ENNReal.ofReal (K' ^ 2) * (ENNReal.ofReal (l ^ 3) * (ENNReal.ofReal (14 * A ^ k) *
          (rt (Nf f₁) * rt (Nf f₂) * rt (Nf f₃)))) := by gcongr
    _ = ENNReal.ofReal (K' ^ 2 * (l ^ 3 * (14 * A ^ k))) *
        (rt (Nf f₁) * rt (Nf f₂) * rt (Nf f₃)) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
    _ ≤ _ := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have h1 : A ^ k ≤ ((K + 14 * K' ^ 2) * θ⁻¹ ^ 2) ^ k := by
          rw [hAdef]
          gcongr
          nlinarith
        calc _ = 14 * K' ^ 2 * l ^ 3 * A ^ k := by ring
          _ ≤ _ := by
            gcongr ?_ * l ^ 3 * ?_
            · linarith

private theorem box_eq (c : ℂ) (r : ℝ) : box c r = Complex.measurableEquivRealProd ⁻¹'
    (Icc (c.re - r) (c.re + r) ×ˢ Icc (c.im - r) (c.im + r)) := by
  ext ξ
  simp only [box, mem_ofPred_eq, Complex.measurableEquivRealProd, mem_preimage, mem_prod, mem_Icc,
    abs_le, Complex.sub_re, Complex.sub_im]
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩
  · rintro ⟨⟨a, b⟩, c, d⟩
    simp at a b c d
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Decay in height of the kernel of the extension operator over a small square. -/
private theorem norm_kernel_le {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ} (hA : Adm φ p P) {c : ℂ}
    (hc : ‖c‖ ≤ 3 / 2) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1 / 2) {t : ℝ} (ht : t ≠ 0) (q : ℂ) :
    ‖∫ ξ in box c r, ch (t * φ ξ + ⟪q, ξ⟫)‖ ≤ 10 / Real.sqrt |t| := by
  -- it suffices to treat negative heights
  wlog htn : t < 0 generalizing t q
  · have h := this (t := -t) (by simpa using ht) (-q) (by
      rcases lt_or_gt_of_ne ht with h | h
      · exact absurd h htn
      · linarith)
    rw [abs_neg] at h
    refine le_trans (le_of_eq ?_) h
    rw [← RCLike.norm_conj, ← integral_conj]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only
    rw [ch_eq, ch_eq, ← Complex.exp_conj]
    congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_left]
    push_cast
    ring
  have h4 : 2 * r ≤ 1 := by linarith
  set F : ℂ → ℂ := fun ξ ↦ ch (t * φ ξ + ⟪q, ξ⟫) with hF
  have hFc : Continuous F := continuous_ch.comp ((continuous_const.mul hA.cont).add (by fun_prop))
  have hmem {a b : ℝ} (ha : a ∈ Icc (c.re - r) (c.re + r)) (hb : b ∈ Icc (c.im - r) (c.im + r)) :
      ‖(⟨a, b⟩ : ℂ)‖ < 4 := by
    have h1 : (⟨a, b⟩ : ℂ) ∈ box c r := by
      constructor <;> simp only [Complex.sub_re, Complex.sub_im, abs_le]
      · constructor <;> linarith [ha.1, ha.2]
      · constructor <;> linarith [hb.1, hb.2]
    have h2 := box_norm h1
    have h3 : ‖(⟨a, b⟩ : ℂ)‖ ≤ ‖(⟨a, b⟩ : ℂ) - c‖ + ‖c‖ := by
      simpa using norm_add_le ((⟨a, b⟩ : ℂ) - c) c
    linarith
  set A := Icc (c.re - r) (c.re + r) with hA'
  set B := Icc (c.im - r) (c.im + r) with hB'
  have hmkc : Continuous fun z : ℝ × ℝ ↦ F ⟨z.1, z.2⟩ :=
    hFc.comp Complex.equivRealProdCLM.symm.continuous
  have hint : IntegrableOn (fun z : ℝ × ℝ ↦ F ⟨z.1, z.2⟩) (A ×ˢ B) :=
    hmkc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h1 : ∫ ξ in box c r, F ξ = ∫ b in B, ∫ a in A, F ⟨a, b⟩ := by
    rw [box_eq]
    have h2 := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding (fun z : ℝ × ℝ ↦ F ⟨z.1, z.2⟩) (A ×ˢ B)
    refine h2.trans ?_
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint]
  have h2π : 0 < -(2 * Real.pi * t) := by nlinarith [Real.pi_pos]
  have hinner (b : ℝ) (hb : b ∈ B) : ‖∫ a in A, F ⟨a, b⟩‖ ≤ 10 / Real.sqrt |t| := by
    have hline (a : ℝ) : HasDerivAt (fun s : ℝ ↦ (⟨s, b⟩ : ℂ)) 1 a := by
      have h3 := (Complex.ofRealCLM.hasDerivAt (x := a)).add_const ((b : ℂ) * Complex.I)
      have h4 : (fun s : ℝ ↦ (⟨s, b⟩ : ℂ)) = fun s : ℝ ↦ Complex.ofRealCLM s + (b : ℂ) *
        Complex.I := by
        ext s
        rw [Complex.mk_eq_add_mul_I]; rfl
      rw [h4]
      simpa using h3
    let ψ (a : ℝ) : ℝ := -2 * Real.pi * (t * φ ⟨a, b⟩ + ⟪q, (⟨a, b⟩ : ℂ)⟫)
    let ψ' (a : ℝ) : ℝ := -2 * Real.pi * (t * (p ⟨a, b⟩).re + q.re)
    let ψ'' (a : ℝ) : ℝ := -2 * Real.pi * (t * (P ⟨a, b⟩ 1).re)
    have hd1 (a : ℝ) (ha : a ∈ A) : HasDerivAt ψ (ψ' a) a := by
      have h3 := (hA.dφ _ (hmem ha hb)).comp_hasDerivAt a (hline a)
      have h4 := (innerSL ℝ q).hasFDerivAt.comp_hasDerivAt a (hline a)
      refine (((h3.const_mul t).add h4).const_mul (-2 * Real.pi)).congr_deriv ?_
      simp [ψ', Complex.inner]
    have hd2 (a : ℝ) (ha : a ∈ A) : HasDerivAt ψ' (ψ'' a) a := by
      have h3 := (hA.dp _ (hmem ha hb)).comp_hasDerivAt a (hline a)
      have h4 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt a h3
      exact ((h4.const_mul t).add_const q.re).const_mul (-2 * Real.pi)
    have hc2 : ContinuousOn ψ'' A := by
      have h3 : ContinuousOn (fun a : ℝ ↦ P ⟨a, b⟩) A := by
        refine hA.Pc.comp (fun a _ ↦ (hline a).continuousAt.continuousWithinAt) fun a ha ↦
          hmem ha hb
      exact ((Complex.continuous_re.comp_continuousOn
        (h3.clm_apply continuousOn_const)).const_mul t).const_mul (-2 * Real.pi)
    have hlow (a : ℝ) (ha : a ∈ A) : |t| ≤ ψ'' a := by
      have h3 := (P ⟨a, b⟩ - ContinuousLinearMap.id ℝ ℂ).le_of_opNorm_le (hA.hP _ (hmem ha hb)) 1
      have h4 := (Complex.abs_re_le_norm _).trans h3
      simp only [sub_apply, ContinuousLinearMap.id_apply, Complex.sub_re,
        Complex.one_re, norm_one, mul_one] at h4
      have h5 : (99 : ℝ) / 100 ≤ (P ⟨a, b⟩ 1).re := by linarith [(abs_le.1 h4).1]
      have h6 : ψ'' a = -(2 * Real.pi * t) * (P ⟨a, b⟩ 1).re := by simp only [ψ'']; ring
      rw [h6, abs_of_neg htn]
      have h7 : -t ≤ -(2 * Real.pi * t) * (99 / 100) := by nlinarith [Real.pi_gt_three]
      exact h7.trans (by gcongr)
    have hv := vdc_second (a := c.re - r) (b := c.re + r) (by linarith) (abs_pos.2 ht) hd1 hd2 hc2
      hlow
    rw [hA', integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    refine le_trans (le_of_eq ?_) hv
    congr 1
    refine intervalIntegral.integral_congr fun a _ ↦ ?_
    simp only [hF, ch_eq, ψ]
  rw [h1]
  refine (norm_setIntegral_le_of_norm_le_const (C := 10 / Real.sqrt |t|) (by simp [hB'])
    hinner).trans ?_
  rw [hB', Real.volume_real_Icc_of_le (by linarith)]
  exact mul_le_of_le_one_right (by positivity) (by linarith)

/-- The adjoint of the extension operator. -/
private def SH (φ : ℂ → ℝ) (H : ℂ × ℝ → ℂ) (ξ : ℂ) : ℂ := ∫ y, H y * ch (y.2 * φ ξ + ⟪y.1, ξ⟫)

private theorem continuous_phase {φ : ℂ → ℝ} (hφ : Continuous φ) :
    Continuous fun q : ℂ × (ℂ × ℝ) ↦ ch (q.2.2 * φ q.1 + ⟪q.2.1, q.1⟫) :=
  continuous_ch.comp (by fun_prop)

private theorem norm_SH_le (φ : ℂ → ℝ) (H : ℂ × ℝ → ℂ) (ξ : ℂ) : ‖SH φ H ξ‖ ≤ ∫ y, ‖H y‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp only [norm_mul, norm_ch, mul_one]

private theorem measurable_SH {φ : ℂ → ℝ} (hφ : Continuous φ) {H : ℂ × ℝ → ℂ} (hH : Measurable H) :
    Measurable (SH φ H) := by
  have h : Measurable fun q : ℂ × (ℂ × ℝ) ↦ H q.2 * ch (q.2.2 * φ q.1 + ⟪q.2.1, q.1⟫) :=
    (hH.comp measurable_snd).mul (continuous_phase hφ).measurable
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private theorem integral_mul_Ex {φ : ℂ → ℝ} (hφ : Continuous φ) {H : ℂ × ℝ → ℂ} (hH : Integrable H)
    (hHm : Measurable H) {f : ℂ → ℂ} (hf : Bdd f) (hfi : Integrable f) :
    ∫ y, H y * Ex φ f y = ∫ ξ, f ξ * SH φ H ξ := by
  have h1 : Integrable (Function.uncurry fun (y : ℂ × ℝ) (ξ : ℂ) ↦
      H y * (ch (y.2 * φ ξ + ⟪y.1, ξ⟫) * f ξ)) (volume.prod volume) := by
    refine (hH.norm.mul_prod hfi.norm).mono' ?_ (Filter.Eventually.of_forall fun q ↦ ?_)
    · exact ((hHm.comp measurable_fst).mul (((continuous_phase hφ).comp
        continuous_swap).measurable.mul (hf.meas.comp measurable_snd))).aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, norm_ch, one_mul, le_refl]
  calc _ = ∫ y, ∫ ξ, H y * (ch (y.2 * φ ξ + ⟪y.1, ξ⟫) * f ξ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        simp only
        rw [Ex_eq, integral_const_mul]
    _ = ∫ ξ, ∫ y, H y * (ch (y.2 * φ ξ + ⟪y.1, ξ⟫) * f ξ) := integral_integral_swap h1
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        simp only
        rw [SH, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        simp only
        ring

private theorem conj_ch (h : ℝ) : conj (ch h) = ch (-h) := by
  rw [ch_eq, ch_eq, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The density of an adjoint, cut off to a small square. -/
private def cutSH (φ : ℂ → ℝ) (D : Set ℂ) (H : ℂ × ℝ → ℂ) : ℂ → ℂ := D.indicator (SH φ H)

private theorem Bdd.indicator {f : ℂ → ℂ} (hf : Bdd f) {D : Set ℂ} (hD : MeasurableSet D) :
    Bdd (D.indicator f) := by
  obtain ⟨M, hM⟩ := hf.bdd
  refine ⟨hf.meas.indicator hD, M, fun ξ ↦ ?_⟩
  exact (norm_indicator_le_norm_self f ξ).trans (hM ξ)

private theorem Bdd.conj {f : ℂ → ℂ} (hf : Bdd f) : Bdd fun ξ ↦ conj (f ξ) := by
  obtain ⟨M, hM⟩ := hf.bdd
  exact ⟨Complex.continuous_conj.measurable.comp hf.meas, M, fun ξ ↦ by
    rw [RCLike.norm_conj]; exact hM ξ⟩

private theorem Cp_cutSH {φ : ℂ → ℝ} (hφ : Continuous φ) {c : ℂ} {l : ℝ} (hc : ‖c‖ ≤ 3 / 2)
    (hl : 2 ≤ l)
    {H : ℂ × ℝ → ℂ} (hHm : Measurable H) : Cp (cutSH φ (box c (1 / l)) H) c l :=
  ⟨Bdd.indicator ⟨measurable_SH hφ hHm, _, norm_SH_le φ H⟩ (measurableSet_box _ _), hc, hl,
    fun _ hξ ↦ indicator_of_notMem hξ _⟩

private theorem Cp.conj {f : ℂ → ℂ} {c : ℂ} {l : ℝ} (h : Cp f c l) : Cp (fun ξ ↦ conj (f ξ)) c l :=
  ⟨h.bdd.conj, h.hc, h.hl, fun ξ hξ ↦ by rw [h.supp ξ hξ, map_zero]⟩

/-- Data separated in height have almost orthogonal adjoints. -/
private theorem norm_cutSH_pair_le {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ} (hA : Adm φ p P)
    {c : ℂ}
    {l : ℝ} (hc : ‖c‖ ≤ 3 / 2) (hl : 2 ≤ l) {H H' : ℂ × ℝ → ℂ} (hH : Integrable H)
    (hHm : Measurable H) (hH' : Integrable H') (hHm' : Measurable H') {R : ℝ} (hR : 0 < R)
    (hsep : ∀ y y', H y ≠ 0 → H' y' ≠ 0 → R ≤ |y.2 - y'.2|) :
    ‖∫ ξ, cutSH φ (box c (1 / l)) H ξ * conj (cutSH φ (box c (1 / l)) H' ξ)‖ ≤
      10 / Real.sqrt R * (∫ y, ‖H y‖) * ∫ y, ‖H' y‖ := by
  set D := box c (1 / l) with hD
  have hDm : MeasurableSet D := measurableSet_box _ _
  have hl0 : 0 < l := by linarith
  have hr1 : 1 / l ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hl
  have hc' := (Cp_cutSH hA.cont hc hl hHm').conj
  have h1 : ∫ ξ, cutSH φ D H ξ * conj (cutSH φ D H' ξ) =
      ∫ y, H y * Ex φ (fun ξ ↦ conj (cutSH φ D H' ξ)) y := by
    rw [integral_mul_Ex hA.cont hH hHm hc'.bdd hc'.integrable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [cutSH]
    by_cases hξ : ξ ∈ D
    · rw [indicator_of_mem hξ, indicator_of_mem hξ, mul_comm]
    · rw [indicator_of_notMem hξ, indicator_of_notMem hξ]; simp
  have hpt (y : ℂ × ℝ) (hy : H y ≠ 0) : ‖Ex φ (fun ξ ↦ conj (cutSH φ D H' ξ)) y‖ ≤
      10 / Real.sqrt R * ∫ y, ‖H' y‖ := by
    let f' : ℂ → ℂ := D.indicator fun ξ ↦ ch (-(y.2 * φ ξ + ⟪y.1, ξ⟫))
    have hf' : Bdd f' := by
      refine Bdd.indicator ⟨?_, 1, fun ξ ↦ (norm_ch _).le⟩ hDm
      exact (continuous_ch.comp (((continuous_const.mul hA.cont).add (by fun_prop)).neg)).measurable
    have hfi' : Integrable f' := hf'.integrable_of_supp hDm (volume_box_ne_top _ (by positivity))
      fun ξ hξ ↦ indicator_of_notMem hξ _
    have h2 : Ex φ (fun ξ ↦ conj (cutSH φ D H' ξ)) y = conj (∫ y', H' y' * Ex φ f' y') := by
      rw [integral_mul_Ex hA.cont hH' hHm' hf' hfi', ← integral_conj, Ex_eq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      simp only [f', cutSH]
      by_cases hξ : ξ ∈ D
      · rw [indicator_of_mem hξ, indicator_of_mem hξ, map_mul, conj_ch, neg_neg]
      · rw [indicator_of_notMem hξ, indicator_of_notMem hξ]; simp
    rw [h2, RCLike.norm_conj, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hH'.norm.const_mul _)
      (Filter.Eventually.of_forall fun y' ↦ ?_)
    by_cases hy' : H' y' = 0
    · simp [hy']
    have hs := hsep y y' hy hy'
    have h3 : Ex φ f' y' = ∫ ξ in D, ch ((y'.2 - y.2) * φ ξ + ⟪y'.1 - y.1, ξ⟫) := by
      rw [Ex_eq, ← integral_indicator hDm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      simp only [f']
      by_cases hξ : ξ ∈ D
      · rw [indicator_of_mem hξ, indicator_of_mem hξ, ← ch_add, inner_sub_left]
        congr 1; ring
      · rw [indicator_of_notMem hξ, indicator_of_notMem hξ, mul_zero]
    have hne : y'.2 - y.2 ≠ 0 := fun h ↦ by
      rw [abs_sub_comm, h, abs_zero] at hs; linarith
    have h4 := norm_kernel_le hA hc (by positivity) hr1 hne (y'.1 - y.1)
    rw [norm_mul, mul_comm, h3]
    gcongr
    refine h4.trans ?_
    rw [abs_sub_comm] at hs
    gcongr
  rw [h1]
  calc _ ≤ ∫ y, ‖H y‖ * (10 / Real.sqrt R * ∫ y, ‖H' y‖) := by
        refine norm_integral_le_of_norm_le (hH.norm.mul_const _)
          (Filter.Eventually.of_forall fun y ↦ ?_)
        by_cases hy : H y = 0
        · simp [hy]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hpt y hy) (norm_nonneg _)
    _ = _ := by rw [integral_mul_const]; ring

private theorem Cp.Nf_eq {f : ℂ → ℂ} {c : ℂ} {l : ℝ} (h : Cp f c l) :
    Integrable (fun ξ ↦ ‖f ξ‖ ^ 2) ∧ Nf f = ENNReal.ofReal (∫ ξ, ‖f ξ‖ ^ 2) := by
  have h1 : Integrable fun ξ ↦ ‖f ξ‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm h.bdd.meas.aestronglyMeasurable).1
      (h.bdd.memLp_two h.integrable)
  refine ⟨h1, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal h1 (Filter.Eventually.of_forall fun ξ ↦ sq_nonneg _), Nf]
  refine lintegral_congr fun ξ ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem enorm_integral_mul_le_rt {f g : ℂ → ℂ} (hf : Measurable f) (hg : Measurable g) :
    ‖∫ ξ, f ξ * g ξ‖ₑ ≤ rt (Nf f) * rt (Nf g) := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hsq (a : ℝ≥0∞) : rt (a ^ 2) = a := by
    rw [rt, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; simp
  have h := lintegral_rt_mul_rt_le (μ := volume) (hf.eNorm.pow_const 2) (hg.eNorm.pow_const 2)
  simp only [hsq] at h
  simp only [eNorm_mul]
  exact h

/-- A finite family with almost orthogonality for distant indices. -/
private theorem integral_sq_sum_le {a : ℤ → ℂ → ℂ} {c : ℂ} {l : ℝ} (ha : ∀ k, Cp (a k) c l)
    (K : Finset ℤ)
    {δ : ℝ} {h : ℤ → ℝ} (hδ : 0 ≤ δ) (h0 : ∀ k, 0 ≤ h k)
    (hfar : ∀ k j, 2 ≤ |k - j| → ‖∫ ξ, a k ξ * conj (a j ξ)‖ ≤ δ * h k * h j) :
    ∫ ξ, ‖∑ k ∈ K, a k ξ‖ ^ 2 ≤ 3 * (∑ k ∈ K, ∫ ξ, ‖a k ξ‖ ^ 2) + δ * (∑ k ∈ K, h k) ^ 2 := by
  set n : ℤ → ℝ := fun k ↦ ∫ ξ, ‖a k ξ‖ ^ 2 with hn
  have hn0 (k : ℤ) : 0 ≤ n k := integral_nonneg fun ξ ↦ sq_nonneg _
  have hint (k j : ℤ) : Integrable fun ξ ↦ a k ξ * conj (a j ξ) := by
    refine ((ha k).bdd.mul (ha j).bdd.conj).integrable_of_supp (measurableSet_box c (1 / l))
      (volume_box_ne_top _ (by have := (ha k).hl; positivity)) fun ξ hξ ↦ ?_
    rw [(ha k).supp ξ hξ, zero_mul]
  have hnear (k j : ℤ) : ‖∫ ξ, a k ξ * conj (a j ξ)‖ ≤ (n k + n j) / 2 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have h1 : (n k + n j) / 2 = ∫ ξ, (‖a k ξ‖ ^ 2 + ‖a j ξ‖ ^ 2) / 2 := by
      rw [integral_div, integral_add (ha k).Nf_eq.1 (ha j).Nf_eq.1]
    rw [h1]
    refine integral_mono (hint k j).norm (((ha k).Nf_eq.1.add (ha j).Nf_eq.1).div_const 2) fun ξ ↦
      ?_
    simp only [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖a k ξ‖ - ‖a j ξ‖)]
  have hexp : ((∫ ξ, ‖∑ k ∈ K, a k ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ K, ∑ j ∈ K, ∫ ξ, a k ξ * conj (a j ξ) := by
    rw [← integral_complex_ofReal]
    have h1 : ∀ ξ, ((‖∑ k ∈ K, a k ξ‖ ^ 2 : ℝ) : ℂ) = ∑ k ∈ K, ∑ j ∈ K, a k ξ * conj (a j ξ) := by
      intro ξ
      push_cast
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    simp only [h1]
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦ hint k j]
    exact Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun j _ ↦ hint k j
  have hle : ∫ ξ, ‖∑ k ∈ K, a k ξ‖ ^ 2 ≤
      ∑ k ∈ K, ∑ j ∈ K, ((if |k - j| ≤ 1 then (n k + n j) / 2 else 0) + δ * h k * h j) := by
    have h1 : ∫ ξ, ‖∑ k ∈ K, a k ξ‖ ^ 2 = ‖((∫ ξ, ‖∑ k ∈ K, a k ξ‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun ξ ↦ sq_nonneg _)]
    rw [h1, hexp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have h2 : 0 ≤ δ * h k * h j := mul_nonneg (mul_nonneg hδ (h0 k)) (h0 j)
    split_ifs with hkj
    · linarith [hnear k j]
    · rw [zero_add]; exact hfar k j (by omega)
  have hcard (k : ℤ) : ((K.filter fun j ↦ |k - j| ≤ 1).card : ℝ) ≤ 3 := by
    have h1 : (K.filter fun j ↦ |k - j| ≤ 1) ⊆ Finset.Icc (k - 1) (k + 1) := by
      intro j hj
      have := abs_le.1 (Finset.mem_filter.1 hj).2
      rw [Finset.mem_Icc]
      omega
    have h2 := Finset.card_le_card h1
    rw [Int.card_Icc] at h2
    have h3 : (k + 1 + 1 - (k - 1)).toNat = 3 := by omega
    rw [h3] at h2
    exact_mod_cast h2
  have hs1 : ∑ k ∈ K, ∑ j ∈ K, (if |k - j| ≤ 1 then n k / 2 else 0) ≤ 3 / 2 * ∑ k ∈ K, n k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    nlinarith [hcard k, hn0 k]
  have hs2 : ∑ k ∈ K, ∑ j ∈ K, (if |k - j| ≤ 1 then n j / 2 else 0) ≤ 3 / 2 * ∑ k ∈ K, n k := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) hs1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [abs_sub_comm]
  have hs3 : ∑ k ∈ K, ∑ j ∈ K, δ * h k * h j = δ * (∑ k ∈ K, h k) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine hle.trans ?_
  have h5 : ∀ k j : ℤ, ((if |k - j| ≤ 1 then (n k + n j) / 2 else 0) + δ * h k * h j) =
      (if |k - j| ≤ 1 then n k / 2 else 0) + (if |k - j| ≤ 1 then n j / 2 else 0) +
        δ * h k * h j := by
    intro k j
    split_ifs <;> ring
  simp only [h5, Finset.sum_add_distrib]
  rw [hs3]
  linarith

/-- The phase factor that makes a product nonnegative. -/
private def sg (z : ℂ) : ℂ := conj z / (‖z‖ : ℂ)

private theorem sg_mul (z : ℂ) : sg z * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · simp [h, sg]
  · have h1 : (‖z‖ : ℂ) ≠ 0 := by simpa using h
    rw [sg, div_mul_eq_mul_div, div_eq_iff h1, mul_comm, Complex.mul_conj']
    ring

private theorem norm_sg_le (z : ℂ) : ‖sg z‖ ≤ 1 := by
  rw [sg, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm]
  exact div_self_le_one _

private theorem measurable_sg : Measurable sg := by
  unfold sg
  exact (Complex.continuous_conj.measurable).div
    (Complex.measurable_ofReal.comp measurable_norm)

/-- Passing from one density to a square-summable family of densities, one for each time slab. -/
private theorem slab_step {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ} (hA : Adm φ p P) {c : ℂ}
    {l : ℝ} (hc : ‖c‖ ≤ 3 / 2) (hl : 2 ≤ l) {R : ℝ} (hR : 0 < R) (K : Finset ℤ) {E : Set (ℂ × ℝ)}
    (hE : MeasurableSet E) (hEf : volume E ≠ ⊤) (hEK : ∀ y ∈ E, ⌊y.2 / R⌋ ∈ K) {W : ℂ × ℝ → ℝ}
    (hW : Measurable W) (h0 : ∀ y, 0 ≤ W y) (h1 : ∀ y ∈ E, W y ≤ 1) {β : ℝ} (hβ : 0 ≤ β)
    (hg : ∀ g : ℤ → ℂ → ℂ, (∀ k, Cp (g k) c l) → ∑ k ∈ K, Nf (g k) ≤ 1 →
      ∫⁻ y in E, ENNReal.ofReal (W y) * ‖Ex φ (g ⌊y.2 / R⌋) y‖ₑ ≤ ENNReal.ofReal β)
    {f : ℂ → ℂ} (hf : Cp f c l) (hf1 : Nf f ≤ 1) :
    ∫⁻ y in E, ENNReal.ofReal (W y) * ‖Ex φ f y‖ₑ ≤
      ENNReal.ofReal (2 * β + 4 / Real.sqrt (Real.sqrt R) * (volume E).toReal) := by
  have hEx := measurable_Ex hA.cont hf.bdd.meas
  let H : ℂ × ℝ → ℂ := E.indicator fun y ↦ (W y : ℂ) * sg (Ex φ f y)
  let Hk (k : ℤ) : ℂ × ℝ → ℂ := {y : ℂ × ℝ | ⌊y.2 / R⌋ = k}.indicator H
  have hSk (k : ℤ) : MeasurableSet {y : ℂ × ℝ | ⌊y.2 / R⌋ = k} :=
    (measurable_snd.div_const R).floor (measurableSet_singleton k)
  have hHm : Measurable H :=
    ((Complex.measurable_ofReal.comp hW).mul (measurable_sg.comp hEx)).indicator hE
  have hHb (y : ℂ × ℝ) : ‖H y‖ ≤ E.indicator (fun _ ↦ (1 : ℝ)) y := by
    by_cases hy : y ∈ E
    · simp only [H, indicator_of_mem hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 y)]
      exact mul_le_one_real (h1 y hy) (norm_nonneg _) (norm_sg_le _)
    · simp only [H, indicator_of_notMem hy, norm_zero, le_refl]
  have hEi : Integrable (E.indicator fun _ ↦ (1 : ℝ)) :=
    (integrable_indicator_iff hE).2 (integrableOn_const hEf)
  have hHi : Integrable H := hEi.mono' hHm.aestronglyMeasurable (Filter.Eventually.of_forall hHb)
  have hHkm (k : ℤ) : Measurable (Hk k) := hHm.indicator (hSk k)
  have hHki (k : ℤ) : Integrable (Hk k) := hHi.indicator (hSk k)
  have hsum (y : ℂ × ℝ) : H y = ∑ k ∈ K, Hk k y := by
    by_cases hy : y ∈ E
    · rw [Finset.sum_eq_single_of_mem ⌊y.2 / R⌋ (hEK y hy)]
      · simp only [Hk]; rw [indicator_of_mem]; rfl
      · intro k _ hk
        simp only [Hk]; rw [indicator_of_notMem]; exact fun h ↦ hk h.symm
    · have hz : H y = 0 := indicator_of_notMem hy _
      rw [hz]
      refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      simp only [Hk, indicator_apply, hz, ite_self]
  set D := box c (1 / l) with hD
  let a (k : ℤ) : ℂ → ℂ := cutSH φ D (Hk k)
  have ha (k : ℤ) : Cp (a k) c l := Cp_cutSH hA.cont hc hl (hHkm k)
  let h (k : ℤ) : ℝ := ∫ y, ‖Hk k y‖
  have hh0 (k : ℤ) : 0 ≤ h k := integral_nonneg fun y ↦ norm_nonneg _
  have hhs : ∑ k ∈ K, h k ≤ (volume E).toReal := by
    rw [← integral_finsetSum _ fun k _ ↦ (hHki k).norm]
    have h2 : (volume E).toReal = ∫ y, E.indicator (fun _ ↦ (1 : ℝ)) y := by
      rw [integral_indicator_const _ hE]; simp [Measure.real]
    rw [h2]
    refine integral_mono (integrable_finsetSum _ fun k _ ↦ (hHki k).norm) hEi fun y ↦ ?_
    refine le_trans (le_of_eq ?_) (hHb y)
    simp only [Hk, norm_indicator_eq_indicator_norm]
    by_cases hy : y ∈ E
    · rw [Finset.sum_eq_single_of_mem ⌊y.2 / R⌋ (hEK y hy)]
      · rw [indicator_of_mem]; rfl
      · intro k _ hk
        rw [indicator_of_notMem]; exact fun h ↦ hk h.symm
    · have hz : ‖H y‖ = 0 := by rw [show H y = 0 from indicator_of_notMem hy _, norm_zero]
      rw [hz]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [indicator_apply, hz, ite_self]
  have hr0 : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have hfar : ∀ k j, 2 ≤ |k - j| → ‖∫ ξ, a k ξ * conj (a j ξ)‖ ≤ 10 / Real.sqrt R * h k * h j := by
    intro k j hkj
    refine norm_cutSH_pair_le hA hc hl (hHki k) (hHkm k) (hHki j) (hHkm j) hR fun y y' hy hy' ↦ ?_
    have e1 : ⌊y.2 / R⌋ = k := by
      by_contra h
      exact hy (indicator_of_notMem h _)
    have e2 : ⌊y'.2 / R⌋ = j := by
      by_contra h
      exact hy' (indicator_of_notMem h _)
    have f1 := Int.floor_le (y.2 / R)
    have f2 := Int.lt_floor_add_one (y.2 / R)
    have f3 := Int.floor_le (y'.2 / R)
    have f4 := Int.lt_floor_add_one (y'.2 / R)
    rw [e1] at f1 f2
    rw [e2] at f3 f4
    have hq : 1 ≤ |y.2 / R - y'.2 / R| := by
      rcases le_abs.1 hkj with h | h
      · have : (2 : ℝ) ≤ k - j := by exact_mod_cast h
        exact le_abs.2 (Or.inl (by linarith))
      · have : (2 : ℝ) ≤ -(k - j) := by exact_mod_cast h
        exact le_abs.2 (Or.inr (by linarith))
    rwa [← sub_div, abs_div, abs_of_pos hR, le_div_iff₀ hR, one_mul] at hq
  have hSQ := integral_sq_sum_le ha K (by positivity) hh0 hfar
  set N : ℝ := ∑ k ∈ K, ∫ ξ, ‖a k ξ‖ ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun k _ ↦ integral_nonneg fun ξ ↦ sq_nonneg _
  -- the square-summable family
  have hNβ : Real.sqrt N ≤ β := by
    rcases hN0.eq_or_lt with hz | hpos
    · rw [← hz, Real.sqrt_zero]; exact hβ
    set s := Real.sqrt N with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 hpos
    have hs2 : s * s = N := Real.mul_self_sqrt hN0
    let g (k : ℤ) (ξ : ℂ) : ℂ := ((s⁻¹ : ℝ) : ℂ) * conj (a k ξ)
    have hgC (k : ℤ) : Cp (g k) c l :=
      ⟨Bdd.mul ⟨measurable_const, _, fun _ ↦ le_rfl⟩ (ha k).conj.bdd, hc, hl, fun ξ hξ ↦ by
        simp only [g]; rw [(ha k).conj.supp ξ hξ, mul_zero]⟩
    have hgn (k : ℤ) : ∫ ξ, ‖g k ξ‖ ^ 2 = s⁻¹ ^ 2 * ∫ ξ, ‖a k ξ‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      simp only [g, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs]
    have hgs : ∑ k ∈ K, Nf (g k) ≤ 1 := by
      have h2 : ∀ k ∈ K, Nf (g k) = ENNReal.ofReal (s⁻¹ ^ 2 * ∫ ξ, ‖a k ξ‖ ^ 2) := fun k _ ↦ by
        rw [(hgC k).Nf_eq.2, hgn]
      rw [Finset.sum_congr rfl h2, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        mul_nonneg (sq_nonneg _) (integral_nonneg fun ξ ↦ sq_nonneg _), ← Finset.mul_sum, ← hN,
          ← hs2]
      rw [show s⁻¹ ^ 2 * (s * s) = 1 by field_simp, ENNReal.ofReal_one]
    have h3 := hg g hgC hgs
    have h4 (k : ℤ) : ∫ y, Hk k y * Ex φ (g k) y = ((s⁻¹ * ∫ ξ, ‖a k ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [integral_mul_Ex hA.cont (hHki k) (hHkm k) (hgC k).bdd (hgC k).integrable,
        ← integral_const_mul, ← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      simp only [g]
      by_cases hξ : ξ ∈ D
      · have h5 : a k ξ = SH φ (Hk k) ξ := indicator_of_mem hξ _
        rw [← h5, mul_assoc, mul_comm (conj _), Complex.mul_conj']
        push_cast; ring
      · rw [(ha k).supp ξ hξ]; simp
    have hbd (k : ℤ) : ∃ M : ℝ, ∀ y, ‖Ex φ (g k) y‖ ≤ M := by
      refine ⟨∫ ξ, ‖g k ξ‖, fun y ↦ ?_⟩
      rw [Ex_eq]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      simp only [norm_mul, norm_ch, one_mul]
    have hik (k : ℤ) : Integrable fun y ↦ Hk k y * Ex φ (g k) y := by
      obtain ⟨M, hM⟩ := hbd k
      refine ((hHki k).norm.mul_const M).mono' ((hHkm k).mul
        (measurable_Ex hA.cont (hgC k).bdd.meas)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM y) (norm_nonneg _)
    have h5 : (s : ℂ) = ∫ y, ∑ k ∈ K, Hk k y * Ex φ (g k) y := by
      rw [integral_finsetSum _ fun k _ ↦ hik k, Finset.sum_congr rfl fun k _ ↦ h4 k,
        ← Complex.ofReal_sum, ← Finset.mul_sum, ← hN, ← hs2]
      congr 1; field_simp
    have h6 : ENNReal.ofReal s ≤ ∫⁻ y in E, ENNReal.ofReal (W y) * ‖Ex φ (g ⌊y.2 / R⌋) y‖ₑ := by
      have h7 : ENNReal.ofReal s = ‖(s : ℂ)‖ₑ := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      rw [h7, h5]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [← lintegral_indicator hE]
      refine lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ E
      · rw [indicator_of_mem hy, Finset.sum_eq_single_of_mem ⌊y.2 / R⌋ (hEK y hy)]
        · rw [eNorm_mul]
          gcongr
          have h8 : Hk ⌊y.2 / R⌋ y = (W y : ℂ) * sg (Ex φ f y) := by
            simp only [Hk]
            rw [indicator_of_mem (by rfl)]
            exact indicator_of_mem hy _
          rw [h8, ← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 y)]
          exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (h0 y) (norm_sg_le _))
        · intro k _ hk
          have h9 : y ∉ {y : ℂ × ℝ | ⌊y.2 / R⌋ = k} := fun h ↦ hk (Eq.symm h)
          simp only [Hk]; rw [indicator_of_notMem h9, zero_mul]
      · rw [indicator_of_notMem hy]
        refine le_of_eq ?_
        rw [eNorm_eq_zero]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hz : H y = 0 := indicator_of_notMem hy _
        simp only [Hk, indicator_apply, hz, ite_self, zero_mul]
    exact (ENNReal.ofReal_le_ofReal_iff hβ).1 (h6.trans h3)
  -- the original density
  have hlhs : ∫⁻ y in E, ENNReal.ofReal (W y) * ‖Ex φ f y‖ₑ = ‖∫ y, H y * Ex φ f y‖ₑ := by
    have h2 : ∀ y, H y * Ex φ f y = ((E.indicator (fun y ↦ W y * ‖Ex φ f y‖) y : ℝ) : ℂ) := by
      intro y
      by_cases hy : y ∈ E
      · simp only [H, indicator_of_mem hy]
        rw [mul_assoc, sg_mul]; push_cast; rfl
      · simp only [H, indicator_of_notMem hy, zero_mul, Complex.ofReal_zero]
    have h3 : Integrable fun y ↦ E.indicator (fun y ↦ W y * ‖Ex φ f y‖) y := by
      refine (hEi.mul_const (∫ ξ, ‖f ξ‖)).mono'
        ((hW.mul hEx.norm).indicator hE).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ E
      · rw [indicator_of_mem hy, indicator_of_mem hy, Real.norm_of_nonneg
          (mul_nonneg (h0 y) (norm_nonneg _))]
        refine mul_le_mul (h1 y hy) ?_ (norm_nonneg _) zero_le_one
        rw [Ex_eq]
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        simp only [norm_mul, norm_ch, one_mul]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy]; simp
    have h4 : ∀ y, 0 ≤ E.indicator (fun y ↦ W y * ‖Ex φ f y‖) y := fun y ↦
      indicator_nonneg (fun y _ ↦ mul_nonneg (h0 y) (norm_nonneg _)) y
    simp only [h2]
    rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg h4),
      ofReal_integral_eq_lintegral_ofReal h3 (Filter.Eventually.of_forall h4),
      ← lintegral_indicator hE]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy, indicator_of_mem hy, ENNReal.ofReal_mul (h0 y), ofReal_norm]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, ENNReal.ofReal_zero]
  have hSHs (ξ : ℂ) : f ξ * SH φ H ξ = f ξ * ∑ k ∈ K, a k ξ := by
    by_cases hξ : ξ ∈ D
    · congr 1
      have h2 : ∀ k ∈ K, a k ξ = ∫ y, Hk k y * ch (y.2 * φ ξ + ⟪y.1, ξ⟫) :=
        fun k _ ↦ indicator_of_mem hξ _
      rw [Finset.sum_congr rfl h2, ← integral_finsetSum]
      · rw [SH]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        simp only
        rw [hsum y, Finset.sum_mul]
      · intro k _
        have hm : Measurable fun y : ℂ × ℝ ↦ ch (y.2 * φ ξ + ⟪y.1, ξ⟫) :=
          Continuous.measurable (continuous_ch.comp (by fun_prop))
        refine (hHki k).norm.mono' ((hHkm k).mul hm).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y ↦ ?_)
        rw [norm_mul, norm_ch, mul_one]
    · rw [hf.supp ξ hξ, zero_mul, zero_mul]
  have haS : Cp (fun ξ ↦ ∑ k ∈ K, a k ξ) c l := by
    refine ⟨⟨Finset.measurable_sum _ fun k _ ↦ (ha k).bdd.meas, ∑ k ∈ K, ∫ y, ‖Hk k y‖,
      fun ξ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)⟩, hc, hl, fun ξ hξ ↦
        Finset.sum_eq_zero fun k _ ↦ (ha k).supp ξ hξ⟩
    exact (norm_indicator_le_norm_self _ ξ).trans (norm_SH_le _ _ _)
  rw [hlhs, integral_mul_Ex hA.cont hHi hHm hf.bdd hf.integrable,
    integral_congr_ae (Filter.Eventually.of_forall hSHs)]
  refine (enorm_integral_mul_le_rt hf.bdd.meas haS.bdd.meas).trans ?_
  have hV0 : 0 ≤ (volume E).toReal := ENNReal.toReal_nonneg
  set V := (volume E).toReal with hV
  set r := Real.sqrt (Real.sqrt R) with hr
  have hrpos : 0 < r := Real.sqrt_pos.2 hr0
  have hr2 : r ^ 2 = Real.sqrt R := Real.sq_sqrt hr0.le
  have hfin : ∫ ξ, ‖∑ k ∈ K, a k ξ‖ ^ 2 ≤ (2 * β + 4 / r * V) ^ 2 := by
    refine hSQ.trans ?_
    have e1 : N ≤ β ^ 2 := by
      rw [← Real.sq_sqrt hN0]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hNβ 2
    have e2 : (∑ k ∈ K, h k) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ hh0 k) hhs
      2
    have e3 : 10 / Real.sqrt R * (∑ k ∈ K, h k) ^ 2 ≤ (4 / r * V) ^ 2 := by
      calc _ ≤ 16 / Real.sqrt R * V ^ 2 := by gcongr; norm_num
        _ = _ := by rw [← hr2]; field_simp; ring
    have e4 : 0 ≤ 4 / r * V := by positivity
    nlinarith [mul_nonneg hβ e4]
  calc _ ≤ rt 1 * rt (ENNReal.ofReal ((2 * β + 4 / r * V) ^ 2)) := by
        gcongr
        · exact rt_mono hf1
        · refine rt_mono ?_
          rw [haS.Nf_eq.2]
          exact ENNReal.ofReal_le_ofReal hfin
    _ = _ := by
        have e4 : 0 ≤ 2 * β + 4 / r * V := by positivity
        rw [rt, ENNReal.one_rpow, one_mul, rt, ENNReal.ofReal_rpow_of_nonneg (by positivity)
          (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq e4]

private theorem norm_Ex_le_integral (φ : ℂ → ℝ) (f : ℂ → ℂ) (y : ℂ × ℝ) :
    ‖Ex φ f y‖ ≤ ∫ ξ, ‖f ξ‖ := by
  rw [Ex_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp only [norm_mul, norm_ch, one_mul]

private theorem Cp.norm_Ex_le_one {f : ℂ → ℂ} {c : ℂ} {l : ℝ} (h : Cp f c l) (hf : Nf f ≤ 1)
    (φ : ℂ → ℝ)
    (y : ℂ × ℝ) : ‖Ex φ f y‖ ≤ 1 := by
  have hl := h.hl
  have hl0 : 0 < l := by linarith
  have hD := measurableSet_box c (1 / l)
  refine (norm_Ex_le_integral φ f y).trans ?_
  have h1 : ENNReal.ofReal (∫ ξ, ‖f ξ‖) ≤ 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal h.integrable.norm
      (Filter.Eventually.of_forall fun ξ ↦ norm_nonneg _)]
    have hsq (a : ℝ≥0∞) : rt (a ^ 2) = a := by
      rw [rt, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; simp
    calc _ = ∫⁻ ξ, rt ((box c (1 / l)).indicator (fun _ ↦ 1) ξ) * rt (‖f ξ‖ₑ ^ 2) := by
          refine lintegral_congr fun ξ ↦ ?_
          rw [hsq, ofReal_norm]
          by_cases hξ : ξ ∈ box c (1 / l)
          · rw [indicator_of_mem hξ, rt, ENNReal.one_rpow, one_mul]
          · rw [h.supp ξ hξ]; simp
      _ ≤ rt (∫⁻ ξ, (box c (1 / l)).indicator (fun _ ↦ 1) ξ) * rt (∫⁻ ξ, ‖f ξ‖ₑ ^ 2) :=
          lintegral_rt_mul_rt_le (measurable_const.indicator hD) (h.bdd.meas.eNorm.pow_const 2)
      _ ≤ rt 1 * rt 1 := by
          gcongr
          · refine rt_mono ?_
            rw [lintegral_indicator_const hD, one_mul]
            refine (volume_box_le c (by positivity)).trans ?_
            rw [← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            have h2 : 1 / l ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hl
            nlinarith [show 0 ≤ 1 / l by positivity]
          · exact rt_mono hf
      _ = 1 := by simp [rt]
  rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h1

private theorem measurable_Ex_family {φ : ℂ → ℝ} (hφ : Continuous φ) {g : ℤ → ℂ → ℂ}
    (hg : ∀ k, Measurable (g k)) (R : ℝ) : Measurable fun y : ℂ × ℝ ↦ Ex φ (g ⌊y.2 / R⌋) y := by
  have hfl : Measurable fun y : ℂ × ℝ ↦ ⌊y.2 / R⌋ := (measurable_snd.div_const R).floor
  have h : Measurable fun q : (ℂ × ℝ) × ℤ ↦ Ex φ (g q.2) q.1 :=
    measurable_from_prod_countable_left fun k ↦ measurable_Ex hφ (hg k)
  have h2 : Measurable fun y : ℂ × ℝ ↦ (y, ⌊y.2 / R⌋) := measurable_id.prodMk hfl
  have h3 := Measurable.comp (g := fun q : (ℂ × ℝ) × ℤ ↦ Ex φ (g q.2) q.1) h h2
  simpa only [Function.comp_def] using h3

private theorem Ex_shift (φ : ℂ → ℝ) (f : ℂ → ℂ) (s : ℝ) (y : ℂ × ℝ) :
    Ex φ (fun ξ ↦ ch (s * φ ξ) * f ξ) y = Ex φ f (y + (0, s)) := by
  rw [Ex_eq, Ex_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [Prod.snd_add, Prod.fst_add, add_zero]
  rw [← mul_assoc, ← ch_add]
  congr 2
  ring

private theorem lintegral_add_right_prod (F : ℂ × ℝ → ℝ≥0∞) (z : ℂ × ℝ) :
    ∫⁻ y, F (y + z) = ∫⁻ y, F y := by
  have := isAddRightInvariant_prod
  exact lintegral_add_right_eq_self F z

/-- The trilinear estimate for square-summable families, one member for each time slab. -/
private theorem tri_family {φ : ℂ → ℝ} (hφ : Continuous φ) {c₁ c₂ c₃ : ℂ} {l R M : ℝ} (hR : 0 < R)
    (hloc : ∀ {f₁ f₂ f₃ : ℂ → ℂ}, Cp f₁ c₁ l → Cp f₂ c₂ l → Cp f₃ c₃ l →
      ∫⁻ y in slab R, ‖Ex φ f₁ y‖ₑ * ‖Ex φ f₂ y‖ₑ * ‖Ex φ f₃ y‖ₑ ≤
        ENNReal.ofReal M * (rt (Nf f₁) * rt (Nf f₂) * rt (Nf f₃)))
    (hM : 0 ≤ M) (K : Finset ℤ) {E : Set (ℂ × ℝ)} (hE : MeasurableSet E)
    (hEK : ∀ y ∈ E, ⌊y.2 / R⌋ ∈ K) {g₁ g₂ g₃ : ℤ → ℂ → ℂ} (h₁ : ∀ k, Cp (g₁ k) c₁ l)
    (h₂ : ∀ k, Cp (g₂ k) c₂ l) (h₃ : ∀ k, Cp (g₃ k) c₃ l) (n₁ : ∑ k ∈ K, Nf (g₁ k) ≤ 1)
    (n₂ : ∑ k ∈ K, Nf (g₂ k) ≤ 1) (n₃ : ∑ k ∈ K, Nf (g₃ k) ≤ 1) :
    ∫⁻ y in E, ‖Ex φ (g₁ ⌊y.2 / R⌋) y‖ₑ * ‖Ex φ (g₂ ⌊y.2 / R⌋) y‖ₑ * ‖Ex φ (g₃ ⌊y.2 / R⌋) y‖ₑ ≤
      ENNReal.ofReal (2 * M) := by
  let G (k : ℤ) (y : ℂ × ℝ) : ℝ≥0∞ := ‖Ex φ (g₁ k) y‖ₑ * ‖Ex φ (g₂ k) y‖ₑ * ‖Ex φ (g₃ k) y‖ₑ
  let S (k : ℤ) : Set (ℂ × ℝ) := {y | y + (0, -(k * R)) ∈ slab R}
  have hS (k : ℤ) : MeasurableSet (S k) :=
    (measurable_id.add_const ((0, -(k * R)) : ℂ × ℝ)) (measurableSet_slab R)
  have hm {g : ℂ → ℂ} {c : ℂ} (h : Cp g c l) : Measurable fun y ↦ ‖Ex φ g y‖ₑ :=
    (measurable_Ex hφ h.bdd.meas).eNorm
  have hG (k : ℤ) : Measurable (G k) := ((hm (h₁ k)).mul (hm (h₂ k))).mul (hm (h₃ k))
  have hk (k : ℤ) : ∫⁻ y, (S k).indicator (G k) y ≤
      ENNReal.ofReal M * (rt (Nf (g₁ k)) * rt (Nf (g₂ k)) * rt (Nf (g₃ k))) := by
    have hg : Measurable fun ξ ↦ (k * R) * φ ξ := hφ.measurable.const_mul _
    have h := hloc ((h₁ k).ch_mul hg) ((h₂ k).ch_mul hg) ((h₃ k).ch_mul hg)
    simp only [Nf_ch_mul, Ex_shift] at h
    refine le_trans (le_of_eq ?_) h
    rw [← lintegral_indicator (measurableSet_slab R), ← lintegral_add_right_prod _ (0, k * R)]
    refine lintegral_congr fun y ↦ ?_
    have h1 : y + (0, (k : ℝ) * R) ∈ S k ↔ y ∈ slab R := by
      simp only [S, mem_ofPred_eq, add_assoc, Prod.mk_add_mk, add_zero, add_neg_cancel]
      rw [show ((0 : ℂ), (0 : ℝ)) = 0 from rfl, add_zero]
    by_cases hy : y ∈ slab R
    · rw [indicator_of_mem hy, indicator_of_mem (h1.2 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem fun h ↦ hy (h1.1 h)]
  have hrt {a b : ℝ≥0∞} : rt a * rt b ≤ a + b := by
    calc _ ≤ rt (a + b) * rt (a + b) := by
          gcongr <;> [exact rt_mono le_self_add; exact rt_mono le_add_self]
      _ = _ := by rw [← sq, rt_sq]
  calc _ ≤ ∫⁻ y, ∑ k ∈ K, (S k).indicator (G k) y := by
        rw [← lintegral_indicator hE]
        refine lintegral_mono fun y ↦ ?_
        by_cases hy : y ∈ E
        · rw [indicator_of_mem hy]
          refine le_trans ?_ (Finset.single_le_sum (f := fun k ↦ (S k).indicator (G k) y)
            (fun k _ ↦ zero_le) (hEK y hy))
          have hyS : y ∈ S ⌊y.2 / R⌋ := by
            have f1 := Int.floor_le (y.2 / R)
            have f2 := Int.lt_floor_add_one (y.2 / R)
            rw [le_div_iff₀ hR] at f1
            rw [div_lt_iff₀ hR] at f2
            change |y.2 + -(⌊y.2 / R⌋ * R)| ≤ R
            rw [abs_le]
            constructor <;> linarith
          simp only
          rw [indicator_of_mem hyS]
        · rw [indicator_of_notMem hy]; exact zero_le
    _ = ∑ k ∈ K, ∫⁻ y, (S k).indicator (G k) y :=
        lintegral_finsetSum _ fun k _ ↦ (hG k).indicator (hS k)
    _ ≤ ∑ k ∈ K, ENNReal.ofReal M * (Nf (g₁ k) + Nf (g₂ k)) := by
        refine Finset.sum_le_sum fun k hkK ↦ (hk k).trans ?_
        gcongr
        have h3 : rt (Nf (g₃ k)) ≤ 1 := by
          refine (rt_mono ((Finset.single_le_sum (f := fun k ↦ Nf (g₃ k)) (fun _ _ ↦ zero_le)
            hkK).trans n₃)).trans ?_
          simp [rt]
        calc _ ≤ (Nf (g₁ k) + Nf (g₂ k)) * 1 := mul_le_mul' hrt h3
          _ = _ := mul_one _
    _ = ENNReal.ofReal M * (∑ k ∈ K, Nf (g₁ k) + ∑ k ∈ K, Nf (g₂ k)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ENNReal.ofReal M * (1 + 1) := by gcongr
    _ = _ := by
        rw [mul_comm 2, ENNReal.ofReal_mul hM]; norm_num

/-- The measure of a level set is controlled by the local estimate at a large scale. -/
private theorem level_set_le {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ} (hA : Adm φ p P)
    {c₁ c₂ c₃ : ℂ} {l R M : ℝ} (hR : 0 < R)
    (hloc : ∀ {f₁ f₂ f₃ : ℂ → ℂ}, Cp f₁ c₁ l → Cp f₂ c₂ l → Cp f₃ c₃ l →
      ∫⁻ y in slab R, ‖Ex φ f₁ y‖ₑ * ‖Ex φ f₂ y‖ₑ * ‖Ex φ f₃ y‖ₑ ≤
        ENNReal.ofReal M * (rt (Nf f₁) * rt (Nf f₂) * rt (Nf f₃)))
    (hM : 0 ≤ M) {f₁ f₂ f₃ : ℂ → ℂ} (h₁ : Cp f₁ c₁ l) (h₂ : Cp f₂ c₂ l) (h₃ : Cp f₃ c₃ l)
    (n₁ : Nf f₁ ≤ 1) (n₂ : Nf f₂ ≤ 1) (n₃ : Nf f₃ ≤ 1) {X t : ℝ} (ht : 0 < t)
    (hRt : 56 / t ≤ Real.sqrt (Real.sqrt R)) {E : Set (ℂ × ℝ)} (hE : MeasurableSet E)
    (hEX : E ⊆ slab X) (hEf : volume E ≠ ⊤)
    (hEt : ∀ y ∈ E, t ≤ ‖Ex φ f₁ y‖ * ‖Ex φ f₂ y‖ * ‖Ex φ f₃ y‖) :
    volume E ≤ ENNReal.ofReal (32 * M / t) := by
  set K : Finset ℤ := Finset.Icc ⌊-X / R⌋ ⌊X / R⌋ with hK
  have hEK : ∀ y ∈ E, ⌊y.2 / R⌋ ∈ K := by
    intro y hy
    have hy2 : |y.2| ≤ X := hEX hy
    have h := abs_le.1 hy2
    rw [hK, Finset.mem_Icc]
    exact ⟨Int.floor_le_floor (by gcongr; exact h.1), Int.floor_le_floor (by gcongr; exact h.2)⟩
  set V := (volume E).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set r := Real.sqrt (Real.sqrt R) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (Real.sqrt_pos.2 hR)
  set e := 4 / r * V with he
  have he0 : 0 ≤ e := by positivity
  have mE {f : ℂ → ℂ} {c : ℂ} (h : Cp f c l) : Measurable fun y ↦ ‖Ex φ f y‖ :=
    (measurable_Ex hA.cont h.bdd.meas).norm
  have mF {g : ℤ → ℂ → ℂ} {c : ℂ} (h : ∀ k, Cp (g k) c l) :
      Measurable fun y : ℂ × ℝ ↦ ‖Ex φ (g ⌊y.2 / R⌋) y‖ :=
    (measurable_Ex_family hA.cont (fun k ↦ (h k).bdd.meas) R).norm
  have bF {g : ℤ → ℂ → ℂ} {c : ℂ} (h : ∀ k, Cp (g k) c l) (hn : ∑ k ∈ K, Nf (g k) ≤ 1)
      (y : ℂ × ℝ) (hy : y ∈ E) : ‖Ex φ (g ⌊y.2 / R⌋) y‖ ≤ 1 :=
    (h _).norm_Ex_le_one ((Finset.single_le_sum (f := fun k ↦ Nf (g k)) (fun _ _ ↦ zero_le)
      (hEK y hy)).trans hn) φ y
  -- replace the three densities by families one at a time
  have s3 : ∀ g₁ : ℤ → ℂ → ℂ, (∀ k, Cp (g₁ k) c₁ l) → ∑ k ∈ K, Nf (g₁ k) ≤ 1 →
      ∀ g₂ : ℤ → ℂ → ℂ, (∀ k, Cp (g₂ k) c₂ l) → ∑ k ∈ K, Nf (g₂ k) ≤ 1 →
      ∫⁻ y in E, ENNReal.ofReal (‖Ex φ (g₁ ⌊y.2 / R⌋) y‖ * ‖Ex φ (g₂ ⌊y.2 / R⌋) y‖) *
        ‖Ex φ f₃ y‖ₑ ≤ ENNReal.ofReal (2 * (2 * M) + e) := by
    intro g₁ hg₁ m₁ g₂ hg₂ m₂
    refine slab_step hA h₃.hc h₃.hl hR K hE hEf hEK ((mF hg₁).mul (mF hg₂))
      (fun y ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun y hy ↦ mul_le_one_real (bF hg₁ m₁ y hy) (norm_nonneg _) (bF hg₂ m₂ y hy))
      (by positivity) (fun g₃ hg₃ m₃ ↦ ?_) h₃ n₃
    refine le_trans (le_of_eq ?_) (tri_family hA.cont hR hloc hM K hE hEK hg₁ hg₂ hg₃ m₁ m₂ m₃)
    refine lintegral_congr fun y ↦ ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  have s2 : ∀ g₁ : ℤ → ℂ → ℂ, (∀ k, Cp (g₁ k) c₁ l) → ∑ k ∈ K, Nf (g₁ k) ≤ 1 →
      ∫⁻ y in E, ENNReal.ofReal (‖Ex φ (g₁ ⌊y.2 / R⌋) y‖ * ‖Ex φ f₃ y‖) * ‖Ex φ f₂ y‖ₑ ≤
        ENNReal.ofReal (2 * (2 * (2 * M) + e) + e) := by
    intro g₁ hg₁ m₁
    refine slab_step hA h₂.hc h₂.hl hR K hE hEf hEK ((mF hg₁).mul (mE h₃))
      (fun y ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun y hy ↦ mul_le_one_real (bF hg₁ m₁ y hy) (norm_nonneg _) (h₃.norm_Ex_le_one n₃ φ y))
      (by positivity) (fun g₂ hg₂ m₂ ↦ ?_) h₂ n₂
    refine le_trans (le_of_eq ?_) (s3 g₁ hg₁ m₁ g₂ hg₂ m₂)
    refine lintegral_congr fun y ↦ ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
      ofReal_norm, ofReal_norm]
    ring
  have s1 : ∫⁻ y in E, ENNReal.ofReal (‖Ex φ f₂ y‖ * ‖Ex φ f₃ y‖) * ‖Ex φ f₁ y‖ₑ ≤
      ENNReal.ofReal (2 * (2 * (2 * (2 * M) + e) + e) + e) := by
    refine slab_step hA h₁.hc h₁.hl hR K hE hEf hEK ((mE h₂).mul (mE h₃))
      (fun y ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun y _ ↦ mul_le_one_real (h₂.norm_Ex_le_one n₂ φ y) (norm_nonneg _)
        (h₃.norm_Ex_le_one n₃ φ y))
      (by positivity) (fun g₁ hg₁ m₁ ↦ ?_) h₁ n₁
    refine le_trans (le_of_eq ?_) (s2 g₁ hg₁ m₁)
    refine lintegral_congr fun y ↦ ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
      ofReal_norm, ofReal_norm]
    ring
  have hlow : ENNReal.ofReal (t * V) ≤
      ∫⁻ y in E, ENNReal.ofReal (‖Ex φ f₂ y‖ * ‖Ex φ f₃ y‖) * ‖Ex φ f₁ y‖ₑ := by
    calc _ = ∫⁻ _y in E, ENNReal.ofReal t := by
          rw [setLIntegral_const, ENNReal.ofReal_mul ht.le, hV, ENNReal.ofReal_toReal hEf]
      _ ≤ _ := by
          refine setLIntegral_mono' hE fun y hy ↦ ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact ENNReal.ofReal_le_ofReal ((hEt y hy).trans (le_of_eq (by ring)))
  have hfin := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hlow.trans s1)
  have h28 : 7 * e ≤ t / 2 * V := by
    rw [div_le_iff₀ ht] at hRt
    have h1 : 28 / r ≤ t / 2 := by
      rw [div_le_iff₀ hr0]; linarith
    calc 7 * e = 28 / r * V := by rw [he]; ring
      _ ≤ _ := by gcongr
  have hVle : V ≤ 32 * M / t := by
    rw [le_div_iff₀ ht]; linarith
  rw [← ENNReal.ofReal_toReal hEf]
  exact ENNReal.ofReal_le_ofReal hVle

/-- The global trilinear estimate at every exponent `q ≥ 10 / 9`. -/
private theorem exists_tri_global {q θ : ℝ} (hq : 10 / 9 ≤ q) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ l : ℝ, 2 ≤ l ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ}, Adm φ p P →
      ∀ {f₁ f₂ f₃ : ℂ → ℂ} {c₁ c₂ c₃ : ℂ}, Cp f₁ c₁ l → Cp f₂ c₂ l → Cp f₃ c₃ l →
      Nf f₁ ≤ 1 → Nf f₂ ≤ 1 → Nf f₃ ≤ 1 → ‖p c₂ - p c₁‖ ≤ 4 →
      ‖p c₃ - p c₁‖ ≤ 4 → ‖p c₃ - p c₂‖ ≤ 4 → θ ≤ |dt (p c₂ - p c₁) (p c₃ - p c₁)| →
      ∀ X : ℝ, ∫⁻ y in slab X,
        ENNReal.ofReal ((‖Ex φ f₁ y‖ * ‖Ex φ f₂ y‖ * ‖Ex φ f₃ y‖) ^ q) ≤ ENNReal.ofReal C := by
  have hq0 : 0 ≤ q := by linarith
  obtain ⟨K, hK1, hK⟩ := exists_tri_local
  set A := K * θ⁻¹ ^ 2 with hAd
  have hθi : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ).2 hθ1
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ hθi)
  set L := 2 * A ^ 40 with hLd
  have hL2 : 2 ≤ L := by have := one_le_pow₀ hA1 (n := 40); linarith
  have hAL : A ^ 40 ≤ L := by have := one_le_pow₀ hA1 (n := 40); linarith
  have hL0 : 0 < L := by linarith
  set l := 15 * L with hl
  have hl2 : 2 ≤ l := by linarith
  set I : ℝ := ∫ t in Ioc (0 : ℝ) 1, t ^ (q - 21 / 10) with hI
  have hIi : IntegrableOn (fun t : ℝ ↦ t ^ (q - 21 / 10)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg ht.1.le _
  set C₁ := 32 * (K * l ^ 3) * (56 * L) ^ (1 / 10 : ℝ) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨l, hl2, q * (C₁ * I), by positivity, ?_⟩
  intro φ p P hA f₁ f₂ f₃ c₁ c₂ c₃ h₁ h₂ h₃ n₁ n₂ n₃ n21 n31 n32 hd X
  set F : ℂ × ℝ → ℝ := fun y ↦ ‖Ex φ f₁ y‖ * ‖Ex φ f₂ y‖ * ‖Ex φ f₃ y‖ with hF
  have hF0 (y : ℂ × ℝ) : 0 ≤ F y := by positivity
  have hF1 (y : ℂ × ℝ) : F y ≤ 1 :=
    mul_le_one_real (mul_le_one_real (h₁.norm_Ex_le_one n₁ φ y) (norm_nonneg _)
      (h₂.norm_Ex_le_one n₂ φ y))
      (norm_nonneg _) (h₃.norm_Ex_le_one n₃ φ y)
  have hm {f : ℂ → ℂ} {c : ℂ} (h : Cp f c l) : Measurable fun y ↦ ‖Ex φ f y‖ :=
    (measurable_Ex hA.cont h.bdd.meas).norm
  have hFm : Measurable F := ((hm h₁).mul (hm h₂)).mul (hm h₃)
  have hloc (k : ℕ) {f₁ f₂ f₃ : ℂ → ℂ} (h₁ : Cp f₁ c₁ l) (h₂ : Cp f₂ c₂ l) (h₃ : Cp f₃ c₃ l) :=
    hK hA h₁ h₂ h₃ hL2 le_rfl hθ hθ1 n21 n31 n32 hd k
  have hlev (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : volume.restrict (slab X) {y | t < F y} ≤
      ENNReal.ofReal (C₁ * t ^ (-(11 / 10) : ℝ)) := by
    have ht0 := ht.1
    have hEm : MeasurableSet ({y | t < F y} ∩ slab X) :=
      (measurableSet_lt measurable_const hFm).inter (measurableSet_slab X)
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hFm)]
    set E := {y | t < F y} ∩ slab X with hE
    -- the level set has finite measure
    have hEf : volume E ≠ ⊤ := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt X (by linarith : 1 < L)
      have h1 := hloc k h₁ h₂ h₃
      have h2 : ENNReal.ofReal t * volume E ≤ ENNReal.ofReal (K * l ^ 3 * A ^ k) := by
        calc _ = ∫⁻ _y in E, ENNReal.ofReal t := by rw [setLIntegral_const]
          _ ≤ ∫⁻ y in E, ‖Ex φ f₁ y‖ₑ * ‖Ex φ f₂ y‖ₑ * ‖Ex φ f₃ y‖ₑ := by
              refine setLIntegral_mono' hEm fun y hy ↦ ?_
              rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
                ← ENNReal.ofReal_mul (by positivity)]
              exact ENNReal.ofReal_le_ofReal (le_of_lt hy.1)
          _ ≤ _ := lintegral_mono_set fun y hy ↦ slab_mono hk.le hy.2
          _ ≤ _ := h1
          _ ≤ ENNReal.ofReal (K * l ^ 3 * A ^ k) * (1 * 1 * 1) := by
              have hr {a : ℝ≥0∞} (h : a ≤ 1) : rt a ≤ 1 := (rt_mono h).trans (by simp [rt])
              gcongr <;> [exact hr n₁; exact hr n₂; exact hr n₃]
          _ = _ := by simp
      intro h
      rw [h, ENNReal.mul_top (by simpa using ht0)] at h2
      exact absurd h2 (by simp)
    -- choose the scale
    have hx1 : 1 ≤ (56 / t) ^ 4 := by
      refine one_le_pow₀ ?_
      rw [le_div_iff₀ ht0]; linarith [ht.2]
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx1 (by linarith : 1 < L)
    have hR0 : 0 < L ^ (n + 1) := by positivity
    have hsq : 56 / t ≤ Real.sqrt (Real.sqrt (L ^ (n + 1))) := by
      have h56 : 0 ≤ 56 / t := by positivity
      refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
      rw [← pow_mul]; exact hn2.le
    have hmain := level_set_le hA hR0 (hloc (n + 1)) (by positivity) h₁ h₂ h₃ n₁ n₂ n₃ ht0 hsq hEm
      inter_subset_right hEf fun y hy ↦ le_of_lt hy.1
    refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
    set u := A ^ (n + 1) with hu
    have hu0 : 0 ≤ u := by positivity
    have hu8 : u ^ 10 ≤ 56 * L / t := by
      have h1 : (u ^ 10) ^ 4 ≤ (56 * L / t) ^ 4 := by
        calc (u ^ 10) ^ 4 = (A ^ 40) ^ (n + 1) := by rw [hu]; ring
          _ ≤ L ^ (n + 1) := by gcongr
          _ = L * L ^ n := by ring
          _ ≤ L ^ 4 * (56 / t) ^ 4 := by
              gcongr
              exact le_self_pow₀ (by linarith) (by norm_num)
          _ = _ := by ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h1
    have hu1 : u ≤ (56 * L) ^ (1 / 10 : ℝ) * t ^ (-(1 / 10) : ℝ) := by
      have h1 : u = (u ^ 10) ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0]; norm_num
      rw [h1, Real.rpow_neg ht0.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) ht0.le]
      exact Real.rpow_le_rpow (by positivity) hu8 (by norm_num)
    have ht98 : t ^ (-(11 / 10) : ℝ) = t ^ (-(1 / 10) : ℝ) / t := by
      rw [show (-(11 / 10) : ℝ) = -(1 / 10) - 1 by norm_num, Real.rpow_sub_one ht0.ne']
    calc 32 * (K * l ^ 3 * u) / t = 32 * (K * l ^ 3) * u / t := by ring
      _ ≤ 32 * (K * l ^ 3) * ((56 * L) ^ (1 / 10 : ℝ) * t ^ (-(1 / 10) : ℝ)) / t := by gcongr
      _ = _ := by rw [ht98, hC₁]; ring
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (Filter.Eventually.of_forall hF0) hFm.aemeasurable
    (by linarith), ENNReal.ofReal_mul (by linarith)]
  gcongr
  calc _ ≤ ∫⁻ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) 1).indicator
        (fun t ↦ ENNReal.ofReal (C₁ * t ^ (q - 21 / 10))) t := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
        by_cases h1 : t ≤ 1
        · have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, h1⟩
          rw [indicator_of_mem ht']
          refine (mul_le_mul_left (hlev t ht') _).trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_mul (mul_nonneg hC₁0 (Real.rpow_nonneg ht'.1.le _)), mul_assoc,
            ← Real.rpow_add ht'.1]
          congr 3
          ring
        · have h2 : {y | t < F y} = ∅ := by
            ext y
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
            exact (hF1 y).trans (not_le.1 h1).le
          rw [h2, measure_empty, zero_mul]; exact zero_le
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (C₁ * t ^ (q - 21 / 10)) := by
        rw [← lintegral_indicator measurableSet_Ioc]
        exact setLIntegral_le_lintegral _ _
    _ = _ := by
        rw [hI, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hIi.const_mul C₁)]
        exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
          mul_nonneg hC₁0 (Real.rpow_nonneg ht.1.le _)

/-- The half-open unit square centred at the origin. -/
private def Q0 : Set ℂ := {ξ | (-(1 / 2) ≤ ξ.re ∧ ξ.re < 1 / 2) ∧ (-(1 / 2) ≤ ξ.im ∧ ξ.im < 1 / 2)}

/-- A measurable density bounded by one and supported in the unit square. -/
private structure Un (f : ℂ → ℂ) : Prop where
  meas : Measurable f
  le : ∀ ξ, ‖f ξ‖ ≤ 1
  supp : ∀ ξ, ξ ∉ Q0 → f ξ = 0

/-- The `γ`-power integral of the extension over a slab. -/
private def Eg (γ : ℝ) (φ : ℂ → ℝ) (f : ℂ → ℂ) (X : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in slab X, ‖Ex φ f y‖ₑ ^ γ

/-- The best constant in the extension estimate over a slab, uniformly over admissible phases. -/
private def Sg (γ X : ℝ) : ℝ≥0∞ :=
  ⨆ (φ : ℂ → ℝ) (p : ℂ → ℂ) (P : ℂ → ℂ →L[ℝ] ℂ) (f : ℂ → ℂ) (_ : Adm φ p P) (_ : Un f), Eg γ φ f X

private theorem le_Sg {γ : ℝ} {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ} (hA : Adm φ p P)
    {f : ℂ → ℂ} (hf : Un f)
    (X : ℝ) : Eg γ φ f X ≤ Sg γ X :=
  le_iSup_of_le φ (le_iSup_of_le p (le_iSup_of_le P (le_iSup_of_le f
    (le_iSup_of_le hA (le_iSup_of_le hf le_rfl)))))

private theorem Q0_sub_box : Q0 ⊆ box 0 (1 / 2) := by
  intro ξ h
  simp only [box, mem_ofPred_eq, sub_zero, abs_le]
  exact ⟨⟨h.1.1, h.1.2.le⟩, h.2.1, h.2.2.le⟩

private theorem Un.cp {f : ℂ → ℂ} (h : Un f) : Cp f 0 2 :=
  ⟨⟨h.meas, 1, h.le⟩, by rw [norm_zero]; norm_num, le_rfl, fun ξ hξ ↦ h.supp ξ fun h' ↦
    hξ (Q0_sub_box h')⟩

private theorem Un.Nf_le {f : ℂ → ℂ} (h : Un f) : Nf f ≤ 1 := by
  have hD := measurableSet_box 0 (1 / 2)
  calc Nf f ≤ ∫⁻ ξ, (box 0 (1 / 2)).indicator (fun _ ↦ 1) ξ := by
        refine lintegral_mono fun ξ ↦ ?_
        by_cases hξ : ξ ∈ box 0 (1 / 2)
        · simp only [indicator_of_mem hξ]
          have h1 : ‖f ξ‖ₑ ≤ 1 := by
            rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (h.le ξ)
          exact pow_le_one₀ zero_le h1
        · have : f ξ = 0 := h.supp ξ fun h' ↦ hξ (Q0_sub_box h')
          simp [this]
    _ ≤ 1 := by
        rw [lintegral_indicator_const hD, one_mul]
        refine (volume_box_le 0 (by norm_num)).trans (le_of_eq ?_)
        norm_num

private theorem Un.ch_mul {f : ℂ → ℂ} (h : Un f) {g : ℂ → ℝ} (hg : Measurable g) :
    Un fun ξ ↦ ch (g ξ) * f ξ :=
  ⟨(continuous_ch.measurable.comp hg).mul h.meas,
    fun ξ ↦ by rw [norm_mul, norm_ch, one_mul]; exact h.le ξ,
    fun ξ hξ ↦ by rw [h.supp ξ hξ, mul_zero]⟩

private theorem Un.norm_Ex_le {f : ℂ → ℂ} (h : Un f) (φ : ℂ → ℝ) (y : ℂ × ℝ) : ‖Ex φ f y‖ ≤ 1 := by
  have hD := measurableSet_box 0 (1 / 2)
  rw [Ex_eq]
  calc _ ≤ ∫ ξ, (box 0 (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) ξ := by
        refine norm_integral_le_of_norm_le ?_ (Filter.Eventually.of_forall fun ξ ↦ ?_)
        · exact (integrable_indicator_iff hD).2
            (integrableOn_const (volume_box_ne_top 0 (by norm_num)))
        · rw [norm_mul, norm_ch, one_mul]
          by_cases hξ : ξ ∈ box 0 (1 / 2)
          · rw [indicator_of_mem hξ]; exact h.le ξ
          · rw [indicator_of_notMem hξ, h.supp ξ fun h' ↦ hξ (Q0_sub_box h')]; simp
    _ ≤ 1 := by
        rw [integral_indicator hD, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
        refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
        refine (volume_box_le 0 (by norm_num)).trans (le_of_eq ?_)
        norm_num

private theorem Sg_ne_top {γ : ℝ} (hγ : 2 ≤ γ) (X : ℝ) : Sg γ X ≠ ⊤ := by
  have h : Sg γ X ≤ ENNReal.ofReal (2 * X) := by
    refine iSup_le fun φ ↦ iSup_le fun p ↦ iSup_le fun P ↦ iSup_le fun f ↦ iSup_le fun hA ↦
      iSup_le fun hf ↦ ?_
    have hm := measurable_Ex hA.cont hf.meas
    calc Eg γ φ f X ≤ ∫⁻ y in slab X, ‖Ex φ f y‖ₑ ^ 2 := by
          refine lintegral_mono fun y ↦ ?_
          have h1 : ‖Ex φ f y‖ₑ ≤ 1 := by
            rw [← ofReal_norm, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (hf.norm_Ex_le φ y)
          rw [← ENNReal.rpow_natCast]
          exact ENNReal.rpow_le_rpow_of_exponent_ge h1 (by exact_mod_cast hγ)
      _ = ∫⁻ t in Icc (-X) X, ∫⁻ q, ‖Ex φ f (q, t)‖ₑ ^ 2 := lintegral_slab (hm.eNorm.pow_const 2) X
      _ ≤ ∫⁻ _t in Icc (-X) X, 1 := by
          refine lintegral_mono fun t ↦ ?_
          have hg : Measurable fun ξ ↦ t * φ ξ := hA.cont.measurable.const_mul t
          have h1 := hf.cp.ch_mul hg
          have h2 := plancherel h1.integrable (h1.bdd.memLp_two h1.integrable)
          refine (le_of_eq h2).trans ?_
          exact (le_of_eq (Nf_ch_mul f _)).trans hf.Nf_le
      _ = _ := by rw [setLIntegral_const, one_mul, Real.volume_Icc]; congr 1; ring
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

/-- The rescaled phase. -/
private def rφ (φ : ℂ → ℝ) (p : ℂ → ℂ) (c : ℂ) (n : ℝ) (η : ℂ) : ℝ :=
  n ^ 2 * (φ (c + (n⁻¹ : ℝ) • η) - φ c - ⟪p c, (n⁻¹ : ℝ) • η⟫)

private theorem Adm.resc {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ} (hA : Adm φ p P) {c : ℂ}
    (hc : ‖c‖ ≤ 1) {n : ℝ} (hn : 2 ≤ n) :
    Adm (rφ φ p c n) (fun η ↦ n • (p (c + (n⁻¹ : ℝ) • η) - p c))
      (fun η ↦ P (c + (n⁻¹ : ℝ) • η)) := by
  have hn0 : 0 < n := by linarith
  have hin {η : ℂ} (hη : ‖η‖ < 4) : ‖c + (n⁻¹ : ℝ) • η‖ < 4 := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : n⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hn
    have h2 : n⁻¹ * ‖η‖ ≤ 2⁻¹ * ‖η‖ := by gcongr
    linarith
  have haff (η : ℂ) : HasFDerivAt (fun η : ℂ ↦ c + (n⁻¹ : ℝ) • η)
      ((n⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ) η :=
    ((hasFDerivAt_id η).const_smul (n⁻¹ : ℝ)).const_add c
  have hac : Continuous fun η : ℂ ↦ c + (n⁻¹ : ℝ) • η := by fun_prop
  refine ⟨?_, ?_, fun v ↦ (hA.Pm v).comp hac.measurable, ?_, fun η hη ↦ ?_, fun η hη ↦ ?_,
    fun η hη ↦ hA.hP _ (hin hη), ?_⟩
  · have h1 : Continuous fun η : ℂ ↦ φ (c + (n⁻¹ : ℝ) • η) := hA.cont.comp hac
    have h2 : Continuous fun η : ℂ ↦ ⟪p c, (n⁻¹ : ℝ) • η⟫ :=
      continuous_const.inner (by fun_prop)
    exact continuous_const.mul ((h1.sub continuous_const).sub h2)
  · exact Measurable.const_smul ((hA.pm.comp hac.measurable).sub_const _) n
  · exact hA.Pc.comp hac.continuousOn fun η hη ↦ hin hη
  · have h1 := (hA.dφ _ (hin hη)).comp η (haff η)
    have h2 : HasFDerivAt (fun η : ℂ ↦ ⟪p c, (n⁻¹ : ℝ) • η⟫)
        ((innerSL ℝ (p c)).comp ((n⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ)) η :=
      (innerSL ℝ (p c)).hasFDerivAt.comp η ((hasFDerivAt_id η).const_smul (n⁻¹ : ℝ))
    have h3 := ((h1.sub_const (φ c)).sub h2).const_mul (n ^ 2)
    refine h3.congr_fderiv ?_
    ext v
    simp only [smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_smul_right, inner_sub_left, smul_eq_mul]
    field_simp
  · have h1 := (hA.dp _ (hin hη)).comp η (haff η)
    have h3 := (h1.sub_const (p c)).const_smul n
    refine h3.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
  · simp

/-- The extension operator under parabolic rescaling. -/
private theorem Ex_resc {φ : ℂ → ℝ} {p : ℂ → ℂ} {c : ℂ} {n : ℝ} (hn : 0 < n) (f : ℂ → ℂ)
    (y : ℂ × ℝ) :
    ‖Ex φ f y‖ = (n ^ 2)⁻¹ * ‖Ex (rφ φ p c n) (fun η ↦ f (c + (n⁻¹ : ℝ) • η))
      ((n⁻¹ : ℝ) • (y.1 + y.2 • p c), (n ^ 2)⁻¹ * y.2)‖ := by
  rw [Ex_eq, Ex_eq]
  set F : ℂ → ℂ := fun ξ ↦ ch (y.2 * φ ξ + ⟪y.1, ξ⟫) * f ξ with hF
  have h1 : ∫ ξ, F ξ = ∫ ξ, F (c + ξ) := (integral_add_left_eq_self F c).symm
  have h2 := Measure.integral_comp_inv_smul (volume : Measure ℂ) (fun ξ ↦ F (c + ξ)) n
  rw [Complex.finrank_real_complex, abs_of_pos (by positivity)] at h2
  have h3 (η : ℂ) : F (c + (n⁻¹ : ℝ) • η) = ch (y.2 * φ c + ⟪y.1, c⟫) *
      (ch ((n ^ 2)⁻¹ * y.2 * rφ φ p c n η + ⟪(n⁻¹ : ℝ) • (y.1 + y.2 • p c), η⟫) *
        f (c + (n⁻¹ : ℝ) • η)) := by
    rw [hF, ← mul_assoc, ← ch_add]
    simp only [rφ, inner_add_right, inner_add_left, real_inner_smul_left, real_inner_smul_right]
    field_simp
    ring_nf
  simp only [h3] at h2
  rw [integral_const_mul] at h2
  rw [h1]
  have h4 := congrArg norm h2
  rw [norm_mul, norm_ch, one_mul, norm_smul, Real.norm_of_nonneg (by positivity)] at h4
  rw [h4, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

private theorem lintegral_smul_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    {G : V → ℝ≥0∞} (hG : Measurable G) {r : ℝ} (hr : r ≠ 0) :
    ∫⁻ x, G (r • x) ∂μ = ENNReal.ofReal |(r ^ Module.finrank ℝ V)⁻¹| * ∫⁻ x, G x ∂μ := by
  calc _ = ∫⁻ x, G x ∂(Measure.map (r • ·) μ) := (lintegral_map hG (measurable_const_smul r)).symm
    _ = _ := by rw [Measure.map_addHaar_smul μ hr, lintegral_smul_measure, smul_eq_mul]

/-- The change of variables behind parabolic rescaling. -/
private theorem lintegral_resc {F : ℂ × ℝ → ℝ≥0∞} (hF : Measurable F) {n : ℝ} (hn : 0 < n) (v : ℂ)
    (X : ℝ) :
    ∫⁻ y in slab X, F ((n⁻¹ : ℝ) • (y.1 + y.2 • v), (n ^ 2)⁻¹ * y.2) =
      ENNReal.ofReal (n ^ 4) * ∫⁻ y in slab ((n ^ 2)⁻¹ * X), F y := by
  have hn2 : (0 : ℝ) < n ^ 2 := by positivity
  have hm : Measurable fun y : ℂ × ℝ ↦ ((n⁻¹ : ℝ) • (y.1 + y.2 • v), (n ^ 2)⁻¹ * y.2) :=
    Continuous.measurable (by fun_prop)
  have hs1 := lintegral_slab (hF.comp hm) X
  simp only [Function.comp_def] at hs1
  rw [hs1, lintegral_slab hF]
  have h1 (t : ℝ) : ∫⁻ q : ℂ, F ((n⁻¹ : ℝ) • (q + t • v), (n ^ 2)⁻¹ * t) =
      ENNReal.ofReal (n ^ 2) * ∫⁻ q, F (q, (n ^ 2)⁻¹ * t) := by
    rw [lintegral_add_right_eq_self (fun q : ℂ ↦ F ((n⁻¹ : ℝ) • q, (n ^ 2)⁻¹ * t)) (t • v)]
    have hq : Measurable fun q : ℂ ↦ (q, (n ^ 2)⁻¹ * t) := measurable_id.prodMk measurable_const
    have h2 := lintegral_smul_eq (volume : Measure ℂ) (hF.comp hq) (inv_pos.2 hn).ne'
    simp only [Function.comp_def] at h2
    rw [h2, Complex.finrank_real_complex]
    congr 2
    rw [abs_of_pos (by positivity)]
    field_simp
  simp only [h1]
  have hmt : Measurable fun t : ℝ ↦ ∫⁻ q, F (q, t) :=
    Measurable.lintegral_prod_left' (f := F) hF
  have hmt2 : Measurable fun t : ℝ ↦ ∫⁻ q, F (q, (n ^ 2)⁻¹ * t) :=
    hmt.comp (measurable_const_mul ((n ^ 2)⁻¹ : ℝ))
  rw [lintegral_const_mul _ hmt2,
    show n ^ 4 = n ^ 2 * n ^ 2 by ring, ENNReal.ofReal_mul hn2.le, mul_assoc]
  congr 1
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
  have h3 := lintegral_smul_eq (volume : Measure ℝ)
    (hmt.indicator (measurableSet_Icc (a := -((n ^ 2)⁻¹ * X)) (b := (n ^ 2)⁻¹ * X)))
    (inv_pos.2 hn2).ne'
  rw [Module.finrank_self, pow_one, inv_inv, abs_of_pos hn2] at h3
  rw [← h3]
  refine lintegral_congr fun t ↦ ?_
  have h4 : t ∈ Icc (-X) X ↔ (n ^ 2)⁻¹ • t ∈ Icc (-((n ^ 2)⁻¹ * X)) ((n ^ 2)⁻¹ * X) := by
    simp only [mem_Icc, smul_eq_mul, ← mul_neg, mul_le_mul_iff_right₀ (inv_pos.2 hn2)]
  by_cases ht : t ∈ Icc (-X) X
  · rw [indicator_of_mem ht, indicator_of_mem (h4.1 ht)]; rfl
  · rw [indicator_of_notMem ht, indicator_of_notMem fun h ↦ ht (h4.2 h)]

/-- Parabolic rescaling for the extension of a density supported in one cell. -/
private theorem Eg_cell_le {γ : ℝ} (hγ : 0 ≤ γ) {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ}
    (hA : Adm φ p P) {c : ℂ}
    (hc : ‖c‖ ≤ 1) {n : ℝ} (hn : 2 ≤ n) {f : ℂ → ℂ} (hf : Measurable f) (hf1 : ∀ ξ, ‖f ξ‖ ≤ 1)
    (hs : ∀ η, η ∉ Q0 → f (c + (n⁻¹ : ℝ) • η) = 0) {X : ℝ} (hX : 0 ≤ X) :
    Eg γ φ f (2 * X) ≤ ENNReal.ofReal (n ^ (4 - 2 * γ)) * Sg γ X := by
  have hn0 : 0 < n := by linarith
  have hac : Continuous fun η : ℂ ↦ c + (n⁻¹ : ℝ) • η := by fun_prop
  have hA' := hA.resc hc hn
  have hU : Un fun η ↦ f (c + (n⁻¹ : ℝ) • η) := ⟨hf.comp hac.measurable, fun η ↦ hf1 _, hs⟩
  set G : ℂ × ℝ → ℝ≥0∞ := fun y ↦
    ‖Ex (rφ φ p c n) (fun η ↦ f (c + (n⁻¹ : ℝ) • η)) y‖ₑ ^ γ with hG
  have hGm : Measurable G := (measurable_Ex hA'.cont hU.meas).eNorm.pow_const _
  have h1 (y : ℂ × ℝ) : ‖Ex φ f y‖ₑ ^ γ = ENNReal.ofReal (n ^ (-(2 * γ))) *
      G ((n⁻¹ : ℝ) • (y.1 + y.2 • p c), (n ^ 2)⁻¹ * y.2) := by
    rw [← ofReal_norm, Ex_resc (p := p) (c := c) hn0 f y, ENNReal.ofReal_mul (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ hγ, ofReal_norm,
      ENNReal.ofReal_rpow_of_pos (by positivity)]
    congr 2
    rw [← Real.rpow_natCast, ← Real.rpow_neg hn0.le, ← Real.rpow_mul hn0.le]
    congr 1
    push_cast; ring
  calc Eg γ φ f (2 * X) = ENNReal.ofReal (n ^ (-(2 * γ))) * (ENNReal.ofReal (n ^ 4) *
        ∫⁻ y in slab ((n ^ 2)⁻¹ * (2 * X)), G y) := by
        rw [← lintegral_resc hGm hn0 (p c), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun y ↦ h1 y
    _ = ENNReal.ofReal (n ^ (4 - 2 * γ)) * ∫⁻ y in slab ((n ^ 2)⁻¹ * (2 * X)), G y := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast n 4,
          ← Real.rpow_add hn0]
        congr 3
        push_cast; ring
    _ ≤ _ := by
        gcongr
        refine (lintegral_mono_set (slab_mono ?_)).trans (le_Sg hA' hU X)
        rw [inv_mul_le_iff₀ (by positivity)]
        have h4 : 2 ≤ n ^ 2 := by nlinarith
        gcongr

/-- A slab of twice the length costs a factor two. -/
private theorem Eg_two_le {γ : ℝ} {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ} (hA : Adm φ p P)
    {f : ℂ → ℂ}
    (hf : Un f) (X : ℝ) : Eg γ φ f (2 * X) ≤ 2 * Sg γ X := by
  have hm := measurable_Ex hA.cont hf.meas
  have := isAddRightInvariant_prod
  have key (s : ℝ) :
      ∫⁻ y in {y : ℂ × ℝ | y + (0, s) ∈ slab X}, ‖Ex φ f y‖ₑ ^ γ ≤ Sg γ X := by
    have hms : MeasurableSet {y : ℂ × ℝ | y + (0, s) ∈ slab X} :=
      (measurable_id.add_const ((0, s) : ℂ × ℝ)) (measurableSet_slab X)
    have hg : Measurable fun ξ ↦ (-s) * φ ξ := hA.cont.measurable.const_mul _
    refine le_trans (le_of_eq ?_) (le_Sg hA (hf.ch_mul hg) X)
    rw [Eg, ← lintegral_indicator hms, ← lintegral_indicator (measurableSet_slab X),
      ← lintegral_add_right_eq_self _ ((0, -s) : ℂ × ℝ)]
    refine lintegral_congr fun y ↦ ?_
    have h0 : y + (0, -s) + (0, s) = y := by
      refine Prod.ext ?_ ?_ <;> simp
    have hsh : Ex φ (fun ξ ↦ ch (-s * φ ξ) * f ξ) y = Ex φ f (y + (0, -s)) := by
      rw [Ex_eq, Ex_eq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      simp only [Prod.snd_add, Prod.fst_add, add_zero]
      rw [← mul_assoc, ← ch_add]
      congr 2
      ring
    by_cases hy : y ∈ slab X
    · rw [indicator_of_mem hy, indicator_of_mem (by rw [mem_ofPred_eq, h0]; exact hy), hsh]
    · rw [indicator_of_notMem hy, indicator_of_notMem (by rw [mem_ofPred_eq, h0]; exact hy)]
  calc Eg γ φ f (2 * X) ≤ ∫⁻ y in {y : ℂ × ℝ | y + (0, X) ∈ slab X} ∪
        {y : ℂ × ℝ | y + (0, -X) ∈ slab X}, ‖Ex φ f y‖ₑ ^ γ := by
        refine lintegral_mono_set fun y hy ↦ ?_
        have hy2 : |y.2| ≤ 2 * X := hy
        rw [abs_le] at hy2
        rcases le_total y.2 0 with h | h
        · left
          change |y.2 + X| ≤ X
          rw [abs_le]; constructor <;> linarith
        · right
          change |y.2 + -X| ≤ X
          rw [abs_le]; constructor <;> linarith
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ Sg γ X + Sg γ X := add_le_add (key X) (key (-X))
    _ = _ := (two_mul _).symm

/-- The index of the grid cell of side `1 / n` containing a point. -/
private def ix (n : ℕ) (ξ : ℂ) : ℤ × ℤ := (⌊n * (ξ.re + 1 / 2)⌋, ⌊n * (ξ.im + 1 / 2)⌋)

/-- The centre of a grid cell. -/
private def gc (n : ℕ) (i : ℤ × ℤ) : ℂ := ⟨(i.1 + 1 / 2) / n - 1 / 2, (i.2 + 1 / 2) / n - 1 / 2⟩

/-- The indices of the cells in the unit square. -/
private def Gd (n : ℕ) : Finset (ℤ × ℤ) := Finset.Ico 0 (n : ℤ) ×ˢ Finset.Ico 0 (n : ℤ)

private theorem ix_mem {n : ℕ} (hn : 0 < n) {ξ : ℂ} (h : ξ ∈ Q0) : ix n ξ ∈ Gd n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key (x : ℝ) (h1 : -(1 / 2) ≤ x) (h2 : x < 1 / 2) :
      ⌊(n : ℝ) * (x + 1 / 2)⌋ ∈ Finset.Ico 0 (n : ℤ) := by
    rw [Finset.mem_Ico]
    refine ⟨Int.floor_nonneg.2 (mul_nonneg hn'.le (by linarith)), Int.floor_lt.2 ?_⟩
    push_cast
    nlinarith
  exact Finset.mem_product.2 ⟨key _ h.1.1 h.1.2, key _ h.2.1 h.2.2⟩

private theorem measurable_ix (n : ℕ) : Measurable (ix n) :=
  (((Complex.measurable_re.add_const _).const_mul _).floor).prodMk
    (((Complex.measurable_im.add_const _).const_mul _).floor)

private theorem ix_bounds {n : ℕ} (hn : 0 < n) (ξ : ℂ) :
    (-(1 / 2) ≤ n * (ξ.re - (gc n (ix n ξ)).re) ∧ n * (ξ.re - (gc n (ix n ξ)).re) < 1 / 2) ∧
    (-(1 / 2) ≤ n * (ξ.im - (gc n (ix n ξ)).im) ∧ n * (ξ.im - (gc n (ix n ξ)).im) < 1 / 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key (x : ℝ) : -(1 / 2) ≤ n * (x - ((⌊(n : ℝ) * (x + 1 / 2)⌋ + 1 / 2) / n - 1 / 2)) ∧
      n * (x - ((⌊(n : ℝ) * (x + 1 / 2)⌋ + 1 / 2) / n - 1 / 2)) < 1 / 2 := by
    have h1 := Int.floor_le ((n : ℝ) * (x + 1 / 2))
    have h2 := Int.lt_floor_add_one ((n : ℝ) * (x + 1 / 2))
    have h3 : n * (x - ((⌊(n : ℝ) * (x + 1 / 2)⌋ + 1 / 2) / n - 1 / 2)) =
        n * (x + 1 / 2) - ⌊(n : ℝ) * (x + 1 / 2)⌋ - 1 / 2 := by
      field_simp
      ring
    rw [h3]
    constructor <;> linarith
  exact ⟨key _, key _⟩

private theorem ix_box {n : ℕ} (hn : 0 < n) (ξ : ℂ) : ξ ∈ box (gc n (ix n ξ)) (1 / (2 * n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ix_bounds hn ξ
  have key (x : ℝ) (h1 : -(1 / 2) ≤ n * x) (h2 : n * x < 1 / 2) : |x| ≤ 1 / (2 * n) := by
    rw [le_div_iff₀ (by positivity), ← abs_of_pos (show (0 : ℝ) < 2 * n by positivity), ← abs_mul,
      abs_le]
    constructor <;> linarith
  exact ⟨key _ h1 h2, key _ h3 h4⟩

private theorem norm_sub_gc_le {n : ℕ} (hn : 0 < n) (ξ : ℂ) : ‖ξ - gc n (ix n ξ)‖ ≤ 1 / n := by
  refine (box_norm (ix_box hn ξ)).trans (le_of_eq ?_)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

private theorem gc_abs {n : ℕ} (hn : 0 < n) {i : ℤ × ℤ} (hi : i ∈ Gd n) :
    |(gc n i).re| ≤ 1 / 2 ∧ |(gc n i).im| ≤ 1 / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key (j : ℤ) (hj : j ∈ Finset.Ico 0 (n : ℤ)) : |((j : ℝ) + 1 / 2) / n - 1 / 2| ≤ 1 / 2 := by
    rw [Finset.mem_Ico] at hj
    have h1 : (0 : ℝ) ≤ j := by exact_mod_cast hj.1
    have h2 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj.2
    have h3 : 0 ≤ ((j : ℝ) + 1 / 2) / n := by positivity
    have h4 : ((j : ℝ) + 1 / 2) / n ≤ 1 := by rw [div_le_one hn']; linarith
    rw [abs_le]; constructor <;> linarith
  have h := Finset.mem_product.1 hi
  exact ⟨key _ h.1, key _ h.2⟩

private theorem gc_norm {n : ℕ} (hn : 0 < n) {i : ℤ × ℤ} (hi : i ∈ Gd n) : ‖gc n i‖ ≤ 1 :=
  (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [(gc_abs hn hi).1, (gc_abs hn hi).2])

private theorem gc_sub_re {n : ℕ} (hn : 0 < n) (i j : ℤ × ℤ) :
    n * ((gc n i).re - (gc n j).re) = i.1 - j.1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [gc]; field_simp; ring

private theorem gc_sub_im {n : ℕ} (hn : 0 < n) (i j : ℤ × ℤ) :
    n * ((gc n i).im - (gc n j).im) = i.2 - j.2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [gc]; field_simp; ring

/-- The number of integers in a finite set of small diameter. -/
private theorem card_int_le {s : Finset ℤ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i ∈ s, ∀ j ∈ s, |(i : ℝ) - j| ≤ D) : (s.card : ℝ) ≤ D + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp; linarith
  have h1 : s ⊆ Finset.Icc (s.min' hs) (s.max' hs) := fun x hx ↦
    Finset.mem_Icc.2 ⟨s.min'_le x hx, s.le_max' x hx⟩
  have h2 := Finset.card_le_card h1
  rw [Int.card_Icc] at h2
  have h3 := (abs_le.1 (h _ (s.max'_mem hs) _ (s.min'_mem hs))).2
  have h4 : s.min' hs ≤ s.max' hs := s.min'_le _ (s.max'_mem hs)
  have h5 : ((s.max' hs + 1 - s.min' hs).toNat : ℤ) = s.max' hs + 1 - s.min' hs :=
    Int.toNat_of_nonneg (by linarith)
  have h6 : (s.card : ℤ) ≤ s.max' hs + 1 - s.min' hs := by rw [← h5]; exact_mod_cast h2
  have h7 : (s.card : ℝ) ≤ s.max' hs + 1 - s.min' hs := by exact_mod_cast h6
  linarith

/-- A planar set whose fibres and projection are small is small. -/
private theorem card_pair_le {s : Finset (ℤ × ℤ)} {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h1 : ∀ i ∈ s, ∀ j ∈ s, |(i.1 : ℝ) - j.1| ≤ D)
    (h2 : ∀ i ∈ s, ∀ j ∈ s, i.1 = j.1 → |(i.2 : ℝ) - j.2| ≤ E) :
    (s.card : ℝ) ≤ (D + 1) * (E + 1) := by
  classical
  have ha : ((s.image Prod.fst).card : ℝ) ≤ D + 1 := by
    refine card_int_le hD fun a ha b hb ↦ ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
    exact h1 i hi j hj
  have hb (a : ℤ) : ((s.filter fun i ↦ i.1 = a).card : ℝ) ≤ E + 1 := by
    have h3 : (s.filter fun i ↦ i.1 = a).card =
        ((s.filter fun i ↦ i.1 = a).image Prod.snd).card := by
      refine (Finset.card_image_of_injOn fun i hi j hj hij ↦ ?_).symm
      have hi' := (Finset.mem_filter.1 hi).2
      have hj' := (Finset.mem_filter.1 hj).2
      exact Prod.ext (hi'.trans hj'.symm) hij
    rw [h3]
    refine card_int_le hE fun x hx y hy ↦ ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    have hi' := Finset.mem_filter.1 hi
    have hj' := Finset.mem_filter.1 hj
    exact h2 i hi'.1 j hj'.1 (hi'.2.trans hj'.2.symm)
  rw [Finset.card_eq_sum_card_image Prod.fst s]
  push_cast
  calc _ ≤ ∑ _a ∈ s.image Prod.fst, (E + 1) := Finset.sum_le_sum fun a _ ↦ hb a
    _ = (s.image Prod.fst).card * (E + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

private theorem card_pair_le' {s : Finset (ℤ × ℤ)} {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h1 : ∀ i ∈ s, ∀ j ∈ s, |(i.2 : ℝ) - j.2| ≤ D)
    (h2 : ∀ i ∈ s, ∀ j ∈ s, i.2 = j.2 → |(i.1 : ℝ) - j.1| ≤ E) :
    (s.card : ℝ) ≤ (D + 1) * (E + 1) := by
  classical
  have h := card_pair_le (s := s.map (Equiv.prodComm ℤ ℤ).toEmbedding) hD hE (by
    simp only [Finset.mem_map_equiv]
    exact fun i hi j hj ↦ h1 _ hi _ hj) (by
    simp only [Finset.mem_map_equiv]
    exact fun i hi j hj ↦ h2 _ hi _ hj)
  rwa [Finset.card_map] at h

section strip
variable {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ}

private theorem dt_sub_right (u v w : ℂ) : dt u (v - w) = dt u v - dt u w := by
  simp only [dt, Complex.sub_re, Complex.sub_im]; ring

private theorem abs_dt_le (u v : ℂ) : |dt u v| ≤ ‖u‖ * ‖v‖ := by
  have h : dt u v = (conj u * v).im := by
    simp only [dt, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [h]
  exact (Complex.abs_im_le_norm _).trans (by rw [norm_mul, RCLike.norm_conj])

/-- The cells of a strip near a point. -/
private theorem card_strip_le (hA : Adm φ p P) {n : ℕ} (hn : 0 < n) {s : Finset (ℤ × ℤ)}
    (hs : s ⊆ Gd n)
    {u : ℂ} (hu : ‖u‖ = 1) {C₂ D : ℝ} (hC₂ : 0 ≤ C₂) (hD : 0 ≤ D)
    (hstr : ∀ i ∈ s, ∀ j ∈ s, |dt u (p (gc n i) - p (gc n j))| ≤ C₂ / n)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, ‖gc n i - gc n j‖ ≤ D / n) :
    (s.card : ℝ) ≤ (D + 1) * (2 * C₂ + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd1 : ∀ i ∈ s, ∀ j ∈ s, |(i.1 : ℝ) - j.1| ≤ D := fun i hi j hj ↦ by
    rw [← gc_sub_re hn i j, abs_mul, abs_of_pos hn']
    have h := (Complex.abs_re_le_norm _).trans (hdist i hi j hj)
    rw [Complex.sub_re, le_div_iff₀ hn'] at h
    linarith
  have hd2 : ∀ i ∈ s, ∀ j ∈ s, |(i.2 : ℝ) - j.2| ≤ D := fun i hi j hj ↦ by
    rw [← gc_sub_im hn i j, abs_mul, abs_of_pos hn']
    have h := (Complex.abs_im_le_norm _).trans (hdist i hi j hj)
    rw [Complex.sub_im, le_div_iff₀ hn'] at h
    linarith
  -- two cells on a line transverse to the strip are close
  have key : ∀ i ∈ s, ∀ j ∈ s, 7 / 10 * ‖gc n i - gc n j‖ ≤ |dt u (gc n i - gc n j)| →
      ‖gc n i - gc n j‖ ≤ 2 * C₂ / n := by
    intro i hi j hj h
    have h1 := hA.norm_p_sub_le (a := gc n j) (b := gc n i)
      (by linarith [gc_norm hn (hs hj)]) (by linarith [gc_norm hn (hs hi)])
    set z := gc n i - gc n j with hz
    set Z := p (gc n i) - p (gc n j) with hZ
    have h2 : |dt u z| ≤ |dt u Z| + |dt u (Z - z)| := by
      rw [dt_sub_right u Z z]
      have := abs_sub_abs_le_abs_sub (dt u z) (dt u Z)
      rw [abs_sub_comm (dt u Z)]
      linarith
    have h3 : |dt u (Z - z)| ≤ 1 / 100 * ‖z‖ := by
      have := abs_dt_le u (Z - z); rw [hu, one_mul] at this; linarith
    have h4 := hstr i hi j hj
    have h5 : 0 ≤ ‖z‖ := norm_nonneg z
    have h6 : 2 * C₂ / n = 2 * (C₂ / n) := by ring
    rw [h6]; linarith
  have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u
    rw [hu, Complex.normSq_apply] at this
    linarith
  rcases le_total |u.im| |u.re| with h | h
  · have hre : 7 / 10 ≤ |u.re| := by
      have h1 : u.im ^ 2 ≤ u.re ^ 2 := sq_le_sq.2 h
      by_contra h2
      push Not at h2
      have : u.re ^ 2 < (7 / 10) ^ 2 := by rw [← sq_abs]; gcongr
      linarith
    refine card_pair_le hD (by positivity) hd1 fun i hi j hj hij ↦ ?_
    have hr : (gc n i - gc n j).re = 0 := by
      have := gc_sub_re hn i j
      rw [hij, sub_self, mul_eq_zero] at this
      rw [Complex.sub_re]
      exact this.resolve_left hn'.ne'
    have hnm : ‖gc n i - gc n j‖ = |(gc n i - gc n j).im| := by
      refine le_antisymm ((Complex.norm_le_abs_re_add_abs_im _).trans ?_) (Complex.abs_im_le_norm _)
      rw [hr]; simp
    have h1 := key i hi j hj (by
      rw [dt, hr, zero_mul, sub_zero, abs_mul, hnm]; gcongr)
    rw [← gc_sub_im hn i j, abs_mul, abs_of_pos hn', ← Complex.sub_im, ← hnm]
    rw [le_div_iff₀ hn'] at h1; linarith
  · have him : 7 / 10 ≤ |u.im| := by
      have h1 : u.re ^ 2 ≤ u.im ^ 2 := sq_le_sq.2 h
      by_contra h2
      push Not at h2
      have : u.im ^ 2 < (7 / 10) ^ 2 := by rw [← sq_abs]; gcongr
      linarith
    refine card_pair_le' hD (by positivity) hd2 fun i hi j hj hij ↦ ?_
    have hr : (gc n i - gc n j).im = 0 := by
      have := gc_sub_im hn i j
      rw [hij, sub_self, mul_eq_zero] at this
      rw [Complex.sub_im]
      exact this.resolve_left hn'.ne'
    have hnm : ‖gc n i - gc n j‖ = |(gc n i - gc n j).re| := by
      refine le_antisymm ((Complex.norm_le_abs_re_add_abs_im _).trans ?_) (Complex.abs_re_le_norm _)
      rw [hr]; simp
    have h1 := key i hi j hj (by
      rw [dt, hr, mul_zero, zero_sub, abs_neg, abs_mul, hnm, mul_comm |(gc n i - gc n j).re|]
      gcongr)
    rw [← gc_sub_re hn i j, abs_mul, abs_of_pos hn', ← Complex.sub_re, ← hnm]
    rw [le_div_iff₀ hn'] at h1; linarith

set_option maxHeartbeats 800000 in
-- many explicit estimates in one proof
/-- Nearly equal sums of two points of the surface over a strip force the points to be close. -/
private theorem Adm.energy (hA : Adm φ p P) {u a b b' : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1)
    (hb' : ‖b'‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (h1 : |dt u (p a - p b)| ≤ δ)
    (h2 : |dt u (p a - p b')| ≤ δ) :
    ‖a - b‖ * ‖a - b'‖ ≤ 2 * |φ a + φ (b + b' - a) - φ b - φ b'| + 40 * δ := by
  set d := a - b with hd
  set H : ℝ → ℝ := fun s ↦ φ (b + s * d) - φ (b' - d + s * d) with hH
  have hin (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖b + s * d‖ < 4 ∧ ‖b' - d + s * d‖ < 4 := by
    have hd2 : ‖d‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    have hsd : ‖(s : ℂ) * d‖ ≤ ‖d‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    have hsd' : ‖((s : ℂ) - 1) * d‖ ≤ ‖d‖ := by
      rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos (by linarith [hs.2])]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])
    refine ⟨(norm_add_le _ _).trans_lt (by linarith), ?_⟩
    have : b' - d + s * d = b' + (s - 1) * d := by ring
    rw [this]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hline (z : ℂ) (s : ℝ) : HasDerivAt (fun s : ℝ ↦ z + (s : ℂ) * d) d s := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const d).const_add z
    simpa using this
  have hder (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt H (⟪p (b + s * d) - p (b' - d + s * d), d⟫) s := by
    have e1 : HasDerivAt (fun s : ℝ ↦ φ (b + s * d)) ⟪p (b + s * d), d⟫ s :=
      HasFDerivAt.comp_hasDerivAt (l := φ) (f := fun s : ℝ ↦ b + (s : ℂ) * d) s
        (hA.dφ _ (hin s hs).1) (hline b s)
    have e2 : HasDerivAt (fun s : ℝ ↦ φ (b' - d + s * d)) ⟪p (b' - d + s * d), d⟫ s :=
      HasFDerivAt.comp_hasDerivAt (l := φ) (f := fun s : ℝ ↦ b' - d + (s : ℂ) * d) s
        (hA.dφ _ (hin s hs).2) (hline (b' - d) s)
    rw [inner_sub_left]
    exact e1.sub e2
  obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope H _ zero_lt_one
    (fun s hs ↦ (hder s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hder s (Ioo_subset_Icc_self hs))
  have hval : H 1 - H 0 = φ a + φ (b + b' - a) - φ b - φ b' := by
    simp only [hH, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
    rw [show b + d = a by rw [hd]; ring, show b' - d + d = b' by ring,
      show b' - d = b + b' - a by rw [hd]; ring]
    ring
  rw [hval, sub_zero, div_one] at hsl
  rw [← hsl]
  set e := a - b' with he
  have hz : (b + s * d) - (b' - d + s * d) = e := by rw [hd, he]; ring
  have g1 := hA.norm_p_sub_le (hin s (Ioo_subset_Icc_self hs)).2 (hin s (Ioo_subset_Icc_self hs)).1
  rw [hz] at g1
  set E' := p (b + s * d) - p (b' - d + s * d)
  have g2 := hA.norm_p_sub_le (a := b) (b := a) (by linarith) (by linarith)
  have g3 := hA.norm_p_sub_le (a := b') (b := a) (by linarith) (by linarith)
  rw [← hd] at g2
  rw [← he] at g3
  set X := p a - p b with hX
  set Y := p a - p b' with hY
  have hd2 : ‖d‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have he2 : ‖e‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have hXn : ‖X‖ ≤ 101 / 100 * ‖d‖ := by
    have := norm_add_le (X - d) d; rw [sub_add_cancel] at this; linarith
  have hYn : ‖Y‖ ≤ 101 / 100 * ‖e‖ := by
    have := norm_add_le (Y - e) e; rw [sub_add_cancel] at this; linarith
  have hXl : 99 / 100 * ‖d‖ ≤ ‖X‖ := by
    have := norm_sub_norm_le d X; rw [norm_sub_rev d X] at this; linarith
  have hYl : 99 / 100 * ‖e‖ ≤ ‖Y‖ := by
    have := norm_sub_norm_le e Y; rw [norm_sub_rev e Y] at this; linarith
  -- Lagrange's identity for the two chords
  have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u
    rw [hu, Complex.normSq_apply] at this
    linarith
  have hYX : ‖Y‖ * ‖X‖ - 5 * δ ≤ |⟪Y, X⟫| := by
    have i1 (v w : ℂ) : ⟪v, w⟫ = v.re * w.re + v.im * w.im := by
      rw [Complex.inner]; simp; ring
    have l1 (v w : ℂ) : ⟪v, w⟫ = ⟪u, v⟫ * ⟪u, w⟫ + dt u v * dt u w := by
      simp only [i1, dt]
      linear_combination (-(v.re * w.re + v.im * w.im)) * hu2
    have l2 (v : ℂ) : ‖v‖ ≤ |⟪u, v⟫| + |dt u v| := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have : ‖v‖ ^ 2 = ⟪u, v⟫ ^ 2 + dt u v ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, l1]; ring
      rw [this, ← sq_abs ⟪u, v⟫, ← sq_abs (dt u v)]
      nlinarith [abs_nonneg ⟪u, v⟫, abs_nonneg (dt u v)]
    have l3 (v : ℂ) : |⟪u, v⟫| ≤ ‖v‖ := by
      have := abs_real_inner_le_norm u v; rwa [hu, one_mul] at this
    have m1 := l2 X
    have m2 := l2 Y
    have m3 := l3 X
    have m4 := l3 Y
    have m5 := abs_dt_le u Y
    rw [hu, one_mul] at m5
    have m6 : |⟪u, Y⟫| * |⟪u, X⟫| ≤ |⟪Y, X⟫| + |dt u Y| * |dt u X| := by
      rw [← abs_mul, ← abs_mul, l1 Y X]
      have := abs_sub (⟪u, Y⟫ * ⟪u, X⟫ + dt u Y * dt u X) (dt u Y * dt u X)
      rwa [add_sub_cancel_right] at this
    have a1 := abs_nonneg ⟪u, Y⟫
    have a2 := abs_nonneg ⟪u, X⟫
    have a3 := abs_nonneg (dt u Y)
    have a4 := abs_nonneg (dt u X)
    have hX3 : ‖X‖ ≤ 101 / 50 := by linarith
    have hY3 : ‖Y‖ ≤ 101 / 50 := by linarith
    have q1 : ‖Y‖ * ‖X‖ ≤ (|⟪u, Y⟫| + |dt u Y|) * ‖X‖ := by gcongr
    have q2 : |⟪u, Y⟫| * ‖X‖ ≤ |⟪u, Y⟫| * (|⟪u, X⟫| + |dt u X|) := by gcongr
    have q3 : |dt u Y| * ‖X‖ ≤ δ * (101 / 50) := by gcongr
    have q4 : |⟪u, Y⟫| * |dt u X| ≤ 101 / 50 * δ := by gcongr; linarith
    have q5 : |dt u Y| * |dt u X| ≤ δ * (101 / 50) := by
      gcongr
      have := abs_dt_le u X; rw [hu, one_mul] at this; linarith
    nlinarith
  have hEd : |⟪Y, X⟫| ≤ |⟪E', d⟫| + 4 / 100 * (‖e‖ * ‖d‖) := by
    have r1 : ⟪Y, X⟫ = ⟪E', d⟫ + (⟪Y, X - d⟫ + ⟪Y - e, d⟫ - ⟪E' - e, d⟫) := by
      simp only [inner_sub_left, inner_sub_right]; ring
    have r2 := abs_real_inner_le_norm Y (X - d)
    have r3 := abs_real_inner_le_norm (Y - e) d
    have r4 := abs_real_inner_le_norm (E' - e) d
    have r5 : ‖Y‖ * ‖X - d‖ ≤ 101 / 100 * ‖e‖ * (1 / 100 * ‖d‖) := by gcongr
    have r6 : ‖Y - e‖ * ‖d‖ ≤ 1 / 100 * ‖e‖ * ‖d‖ := by gcongr
    have r7 : ‖E' - e‖ * ‖d‖ ≤ 1 / 100 * ‖e‖ * ‖d‖ := by gcongr
    rw [r1]
    have r8 := abs_add_le ⟪E', d⟫ (⟪Y, X - d⟫ + ⟪Y - e, d⟫ - ⟪E' - e, d⟫)
    have r9 := abs_sub (⟪Y, X - d⟫ + ⟪Y - e, d⟫) ⟪E' - e, d⟫
    have r10 := abs_add_le ⟪Y, X - d⟫ ⟪Y - e, d⟫
    have r11 : 0 ≤ ‖e‖ * ‖d‖ := by positivity
    nlinarith
  have hfin : 98 / 100 * (‖e‖ * ‖d‖) ≤ ‖Y‖ * ‖X‖ := by
    calc _ ≤ (99 / 100 * ‖e‖) * (99 / 100 * ‖d‖) := by
          nlinarith [mul_nonneg (norm_nonneg e) (norm_nonneg d)]
      _ ≤ _ := by gcongr
  have := mul_nonneg (norm_nonneg e) (norm_nonneg d)
  have := abs_nonneg ⟪E', d⟫
  nlinarith

end strip

/-- The index of the coarse cell containing a fine cell. -/
private def pr (k : ℕ) (i : ℤ × ℤ) : ℤ × ℤ := (i.1 / k, i.2 / k)

private theorem pr_ix {m k : ℕ} (hk : 0 < k) (ξ : ℂ) : pr k (ix (m * k) ξ) = ix m ξ := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have key (x : ℝ) : ⌊((m * k : ℕ) : ℝ) * x⌋ / (k : ℤ) = ⌊(m : ℝ) * x⌋ := by
    rw [← Int.floor_div_natCast]
    congr 1
    push_cast; field_simp
  exact Prod.ext (key _) (key _)

private theorem pr_mem {m k : ℕ} (hk : 0 < k) {i : ℤ × ℤ} (hi : i ∈ Gd (m * k)) :
    pr k i ∈ Gd m := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have key (j : ℤ) (hj : j ∈ Finset.Ico 0 ((m * k : ℕ) : ℤ)) :
      j / k ∈ Finset.Ico 0 (m : ℤ) := by
    rw [Finset.mem_Ico] at hj ⊢
    refine ⟨Int.ediv_nonneg hj.1 hk'.le, Int.ediv_lt_of_lt_mul hk' ?_⟩
    have := hj.2; push_cast at this; exact this
  have h := Finset.mem_product.1 hi
  exact Finset.mem_product.2 ⟨key _ h.1, key _ h.2⟩

/-- Two cells that are equal or adjacent. -/
private def Nr (i j : ℤ × ℤ) : Prop := |i.1 - j.1| ≤ 1 ∧ |i.2 - j.2| ≤ 1

/-- Fine cells in coarse cells that are not adjacent are separated. -/
private theorem sep_of_not_Nr {m k : ℕ} (hm : 0 < m) (hk : 0 < k) {i j : ℤ × ℤ}
    (h : ¬ Nr (pr k i) (pr k j)) : 1 / (m : ℝ) ≤ ‖gc (m * k) i - gc (m * k) j‖ := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hn : 0 < m * k := Nat.mul_pos hm hk
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have key (a b : ℤ) (hab : ¬ |a / (k : ℤ) - b / k| ≤ 1) : (k : ℝ) ≤ |(a : ℝ) - b| := by
    have h1 := Int.emod_nonneg a hk'.ne'
    have h2 := Int.emod_lt_of_pos a hk'
    have h3 := Int.emod_nonneg b hk'.ne'
    have h4 := Int.emod_lt_of_pos b hk'
    have h5 := Int.mul_ediv_add_emod a k
    have h6 := Int.mul_ediv_add_emod b k
    have h7 : (k : ℤ) ≤ |a - b| := by
      rw [not_le, lt_abs] at hab
      rcases hab with h | h
      · have h8 : (k : ℤ) * 2 ≤ k * (a / k - b / k) := mul_le_mul_of_nonneg_left (by omega) hk'.le
        rw [mul_sub] at h8
        exact le_trans (by linarith) (le_abs_self _)
      · have h8 : (k : ℤ) * 2 ≤ k * (b / k - a / k) := mul_le_mul_of_nonneg_left (by omega) hk'.le
        rw [mul_sub] at h8
        exact le_trans (by linarith) (neg_le_abs _)
    exact_mod_cast h7
  have key2 (d e : ℝ) (h1 : ((m * k : ℕ) : ℝ) * d = e) (h2 : (k : ℝ) ≤ |e|) :
      1 / (m : ℝ) ≤ |d| := by
    rw [← h1, abs_mul, abs_of_nonneg (by positivity)] at h2
    push_cast at h2
    rw [div_le_iff₀ hmr]
    refine le_of_mul_le_mul_right (a := (k : ℝ)) ?_ hkr
    linarith
  rw [Nr, not_and_or] at h
  rcases h with h | h
  · refine (key2 _ _ (gc_sub_re hn i j) (key _ _ h)).trans ?_
    rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  · refine (key2 _ _ (gc_sub_im hn i j) (key _ _ h)).trans ?_
    rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _

open scoped Classical in
private theorem card_Nr_le (s : Finset (ℤ × ℤ)) (j : ℤ × ℤ) :
    ((s.filter fun i ↦ Nr i j).card : ℝ) ≤ 9 := by
  have key {a b c : ℤ} (h1 : |a - c| ≤ 1) (h2 : |b - c| ≤ 1) : |(a : ℝ) - b| ≤ 2 := by
    have h3 : |a - b| ≤ 2 := by
      rw [abs_le] at *; constructor <;> omega
    exact_mod_cast h3
  have h := card_pair_le (s := s.filter fun i ↦ Nr i j) (D := 2) (E := 2) (by norm_num)
    (by norm_num)
    (fun a ha b hb ↦ key (Finset.mem_filter.1 ha).2.1 (Finset.mem_filter.1 hb).2.1)
    (fun a ha b hb _ ↦ key (Finset.mem_filter.1 ha).2.2 (Finset.mem_filter.1 hb).2.2)
  exact h.trans (by norm_num)

open scoped Classical in
/-- A sum over cells is controlled by its largest terms or by a product of two separated terms. -/
private theorem sum_dichotomy {γ : ℝ} (hγ : 0 < γ) (hγ4 : γ ≤ 4) {G : Finset (ℤ × ℤ)} {N : ℝ}
    (hN : 1 ≤ N)
    (hG : (G.card : ℝ) ≤ N) (z : ℤ × ℤ → ℂ) :
    ‖∑ i ∈ G, z i‖ ^ γ ≤ 10 ^ 4 * (∑ i ∈ G, ‖z i‖ ^ γ) +
      N ^ 6 * ∑ q ∈ (G ×ˢ G).filter (fun q ↦ ¬ Nr q.1 q.2), (‖z q.1‖ * ‖z q.2‖) ^ (γ / 2) := by
  have hN0 : 0 < N := by linarith
  have hs1 : 0 ≤ ∑ i ∈ G, ‖z i‖ ^ γ := Finset.sum_nonneg fun i _ ↦ by positivity
  have hs2 : 0 ≤ ∑ q ∈ (G ×ˢ G).filter (fun q ↦ ¬ Nr q.1 q.2), (‖z q.1‖ * ‖z q.2‖) ^ (γ / 2) :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  rcases G.eq_empty_or_nonempty with rfl | hne
  · simp [Real.zero_rpow hγ.ne']
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image G (fun i ↦ ‖z i‖) hne
  set Z := ‖z j‖ with hZd
  have hZ0 : 0 ≤ Z := norm_nonneg _
  by_cases h : ∃ i ∈ G, ¬ Nr i j ∧ Z ≤ N * ‖z i‖
  · obtain ⟨i, hi, hij, hZ⟩ := h
    have h1 : ‖∑ i ∈ G, z i‖ ≤ N * Z := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hmax).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
    have h2 : (‖z i‖ * ‖z j‖) ^ (γ / 2) ≤
        ∑ q ∈ (G ×ˢ G).filter (fun q ↦ ¬ Nr q.1 q.2), (‖z q.1‖ * ‖z q.2‖) ^ (γ / 2) :=
      Finset.single_le_sum (f := fun q : (ℤ × ℤ) × (ℤ × ℤ) ↦ (‖z q.1‖ * ‖z q.2‖) ^ (γ / 2))
        (a := (i, j)) (fun q _ ↦ by positivity)
        (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi, hj⟩, hij⟩)
    have h3 : (N * Z) ^ γ ≤ N ^ 6 * (‖z i‖ * ‖z j‖) ^ (γ / 2) := by
      calc (N * Z) ^ γ = N ^ γ * (Z * Z) ^ (γ / 2) := by
            rw [Real.mul_rpow hN0.le hZ0, ← sq, ← Real.rpow_natCast Z, ← Real.rpow_mul hZ0]
            congr 2
            push_cast; ring
        _ ≤ N ^ γ * (N * (‖z i‖ * ‖z j‖)) ^ (γ / 2) := by
            have : Z * Z ≤ N * (‖z i‖ * ‖z j‖) := by
              calc Z * Z ≤ (N * ‖z i‖) * Z := by gcongr
                _ = _ := by rw [hZd]; ring
            gcongr
        _ = N ^ (γ + γ / 2) * (‖z i‖ * ‖z j‖) ^ (γ / 2) := by
            rw [Real.mul_rpow hN0.le (by positivity), ← mul_assoc, ← Real.rpow_add hN0]
        _ ≤ _ := by
            gcongr
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hN (by push_cast; linarith)
    calc _ ≤ (N * Z) ^ γ := Real.rpow_le_rpow (norm_nonneg _) h1 hγ.le
      _ ≤ _ := h3
      _ ≤ N ^ 6 * ∑ q ∈ (G ×ˢ G).filter (fun q ↦ ¬ Nr q.1 q.2), (‖z q.1‖ * ‖z q.2‖) ^ (γ / 2) := by
          gcongr
      _ ≤ _ := by linarith
  · push Not at h
    have h1 : ‖∑ i ∈ G, z i‖ ≤ 10 * Z := by
      calc _ ≤ ∑ i ∈ G, ‖z i‖ := norm_sum_le _ _
        _ = ∑ i ∈ G.filter (fun i ↦ Nr i j), ‖z i‖ + ∑ i ∈ G.filter (fun i ↦ ¬ Nr i j), ‖z i‖ :=
            (Finset.sum_filter_add_sum_filter_not G (fun i ↦ Nr i j) _).symm
        _ ≤ ∑ _i ∈ G.filter (fun i ↦ Nr i j), Z + ∑ _i ∈ G.filter (fun i ↦ ¬ Nr i j), Z / N := by
            refine add_le_add (Finset.sum_le_sum fun i hi ↦ hmax i (Finset.mem_filter.1 hi).1)
              (Finset.sum_le_sum fun i hi ↦ ?_)
            obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hi
            rw [le_div_iff₀ hN0]
            linarith [h i h2 h3]
        _ ≤ 9 * Z + Z := by
            rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
            refine add_le_add ?_ ?_
            · gcongr
              exact card_Nr_le G j
            · have h4 : ((G.filter fun i ↦ ¬ Nr i j).card : ℝ) ≤ N :=
                le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hG
              calc _ ≤ N * (Z / N) := by gcongr
                _ = Z := by field_simp
        _ = _ := by ring
    calc _ ≤ (10 * Z) ^ γ := Real.rpow_le_rpow (norm_nonneg _) h1 hγ.le
      _ = 10 ^ γ * Z ^ γ := Real.mul_rpow (by norm_num) hZ0
      _ ≤ 10 ^ 4 * ∑ i ∈ G, ‖z i‖ ^ γ := by
          gcongr
          · rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
          · exact Finset.single_le_sum (f := fun i ↦ ‖z i‖ ^ γ) (fun i _ ↦ by positivity) hj
      _ ≤ _ := by have : 0 ≤ N ^ 6 := by positivity
                  nlinarith

/-- The transform of a short interval centred at `b`. -/
private theorem fourier_interval (b s : ℝ) :
    𝓕 ((Ioc (b - 1 / 8) (b + 1 / 8)).indicator fun _ ↦ (1 : ℂ)) s =
      ch (s * b) * ∫ x in Ioc (-(1 / 8) : ℝ) (1 / 8), ch (s * x) := by
  have h0 : 𝓕 ((Ioc (b - 1 / 8) (b + 1 / 8)).indicator fun _ ↦ (1 : ℂ)) s =
      ∫ x, (Ioc (b - 1 / 8) (b + 1 / 8)).indicator (fun x ↦ ch (s * x)) x := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ioc (b - 1 / 8) (b + 1 / 8)
    · simp only [indicator_of_mem hx, smul_eq_mul, mul_one, ch_eq]
      congr 2
    · simp only [indicator_of_notMem hx, smul_zero]
  rw [h0, ← integral_add_right_eq_self _ b, ← integral_const_mul,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Ioc (-(1 / 8) : ℝ) (1 / 8)
  · have hx' : x + b ∈ Ioc (b - 1 / 8) (b + 1 / 8) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp only [indicator_of_mem hx, indicator_of_mem hx']
    rw [← ch_add]
    congr 1
    ring
  · have hx' : x + b ∉ Ioc (b - 1 / 8) (b + 1 / 8) := fun h ↦
      hx ⟨by linarith [h.1], by linarith [h.2]⟩
    simp only [indicator_of_notMem hx, indicator_of_notMem hx']

/-- The transform of the short interval centred at the origin. -/
private def dk (s : ℝ) : ℂ := ∫ x in Ioc (-(1 / 8) : ℝ) (1 / 8), ch (s * x)

private theorem norm_dk_ge {s : ℝ} (hs : |s| ≤ 1) : 1 / 8 ≤ ‖dk s‖ := by
  have hint : IntegrableOn (fun x ↦ ch (s * x)) (Ioc (-(1 / 8) : ℝ) (1 / 8)) :=
    (Continuous.integrableOn_Icc
      (continuous_ch.comp (continuous_const.mul continuous_id))).mono_set Ioc_subset_Icc_self
  have h1 : (dk s).re = ∫ x in Ioc (-(1 / 8) : ℝ) (1 / 8), (ch (s * x)).re := by
    have := integral_re hint
    simpa [dk] using this.symm
  have h2 : ∫ _x in Ioc (-(1 / 8) : ℝ) (1 / 8), (1 / 2 : ℝ) ≤
      ∫ x in Ioc (-(1 / 8) : ℝ) (1 / 8), (ch (s * x)).re := by
    refine setIntegral_mono_on (by simp) hint.re measurableSet_Ioc fun x hx ↦ ?_
    have h3 : (ch (s * x)).re = Real.cos (2 * Real.pi * (s * x)) := by
      rw [ch_eq, Complex.exp_ofReal_mul_I_re, ← Real.cos_neg]
      congr 1
      ring
    rw [h3, ← Real.cos_pi_div_three]
    have hx8 : |x| ≤ 1 / 8 := abs_le.2 ⟨hx.1.le, hx.2⟩
    have h4 : |2 * Real.pi * (s * x)| ≤ Real.pi / 3 := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos, abs_mul]
      have : |s| * |x| ≤ 1 * (1 / 8) := mul_le_mul hs hx8 (abs_nonneg _) zero_le_one
      nlinarith [Real.pi_pos]
    rw [← Real.cos_abs (2 * Real.pi * (s * x))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h4
  have h5 : ∫ _x in Ioc (-(1 / 8) : ℝ) (1 / 8), (1 / 2 : ℝ) = 1 / 8 := by
    rw [setIntegral_const]; norm_num [Measure.real]
  calc (1 : ℝ) / 8 ≤ (dk s).re := by rw [h1]; exact h5.symm.le.trans h2
    _ ≤ ‖dk s‖ := Complex.re_le_norm _

/-- The indicator of the short interval centred at `b`. -/
private def iv (b : ℝ) : ℝ → ℂ := (Ioc (b - 1 / 8) (b + 1 / 8)).indicator fun _ ↦ 1

private theorem integrable_iv (b : ℝ) : Integrable (iv b) :=
  (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))

private theorem memLp_iv (b : ℝ) : MemLp (iv b) 2 volume := by
  have h : volume (Ioc (b - 1 / 8) (b + 1 / 8)) ≠ ⊤ := by simp
  exact memLp_indicator_const (μ := volume) (s := Ioc (b - 1 / 8) (b + 1 / 8)) 2
    measurableSet_Ioc.nullMeasurableSet (1 : ℂ) (Or.inr h)

private theorem fourier_iv (b s : ℝ) : 𝓕 (iv b) s = ch (s * b) * dk s := fourier_interval b s

private theorem continuous_dk : Continuous dk := by
  have h : dk = 𝓕 (iv 0) := by
    ext s
    rw [fourier_iv, mul_zero, ch_eq]; simp
  rw [h]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (integrable_iv 0)

private theorem lintegral_dk : ∫⁻ s, ‖dk s‖ₑ ^ 2 = ENNReal.ofReal (1 / 4) := by
  have h := plancherel (integrable_iv 0) (memLp_iv 0)
  have h1 (s : ℝ) : ‖𝓕 (iv 0) s‖ₑ ^ 2 = ‖dk s‖ₑ ^ 2 := by
    rw [fourier_iv, mul_zero, ch_eq]; simp
  have h2 (x : ℝ) : ‖iv 0 x‖ₑ ^ 2 = (Ioc (0 - 1 / 8 : ℝ) (0 + 1 / 8)).indicator (fun _ ↦ 1) x := by
    by_cases hx : x ∈ Ioc (0 - 1 / 8 : ℝ) (0 + 1 / 8)
    · rw [iv, indicator_of_mem hx, indicator_of_mem hx]; simp
    · rw [iv, indicator_of_notMem hx, indicator_of_notMem hx]; simp
  simp only [h1, h2] at h
  rw [h, lintegral_indicator_const measurableSet_Ioc, one_mul, Real.volume_Ioc]
  norm_num

private theorem enorm_sq_eq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg z), ofReal_norm]

private theorem integrable_dk_sq : Integrable fun s ↦ ‖dk s‖ ^ 2 := by
  refine ⟨(continuous_dk.norm.pow 2).aestronglyMeasurable, ?_⟩
  have h (s : ℝ) : ‖(‖dk s‖ ^ 2 : ℝ)‖ₑ = ‖dk s‖ₑ ^ 2 := by
    rw [enorm_sq_eq, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
  simp only [HasFiniteIntegral, h, lintegral_dk]
  exact ENNReal.ofReal_lt_top

private theorem integral_dk_sq : ∫ s, ‖dk s‖ ^ 2 = 1 / 4 := by
  have h := lintegral_dk
  simp only [enorm_sq_eq] at h
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_dk_sq
    (Filter.Eventually.of_forall fun s ↦ by positivity)] at h
  have h0 : 0 ≤ ∫ s, ‖dk s‖ ^ 2 := integral_nonneg fun s ↦ by positivity
  exact (ENNReal.ofReal_eq_ofReal_iff h0 (by norm_num)).1 h

/-- The one-dimensional weight with compactly supported transform. -/
private def dw (s : ℝ) : ℝ := 64 * ‖dk s‖ ^ 2

private theorem one_le_dw {s : ℝ} (hs : |s| ≤ 1) : 1 ≤ dw s := by
  have := norm_dk_ge hs
  rw [dw]; nlinarith

private theorem dw_nonneg (s : ℝ) : 0 ≤ dw s := by rw [dw]; positivity

/-- The transform of the weight. -/
private def dW (b : ℝ) : ℂ := ∫ s, (dw s : ℂ) * ch (s * b)

private theorem integrable_dw : Integrable dw := integrable_dk_sq.const_mul 64

private theorem norm_dW_le (b : ℝ) : ‖dW b‖ ≤ 16 := by
  calc ‖dW b‖ ≤ ∫ s, dw s := by
        refine norm_integral_le_of_norm_le integrable_dw (Filter.Eventually.of_forall fun s ↦ ?_)
        rw [norm_mul, norm_ch, mul_one, Complex.norm_real, Real.norm_of_nonneg (dw_nonneg s)]
    _ = 16 := by simp only [dw]; rw [integral_const_mul, integral_dk_sq]; norm_num

private theorem integral_pair_eq_zero {b : ℝ} (hb : 1 / 4 ≤ |b|) {c : ℂ} (hc : ‖c‖ = 1) :
    ∫ s, ‖dk s‖ ^ 2 * (c * ch (s * b)).re = 0 := by
  set G : ℝ → ℂ := iv 0 + c • iv b with hG
  have hGi : Integrable G := (integrable_iv 0).add ((integrable_iv b).smul c)
  have hG2 : MemLp G 2 volume := (memLp_iv 0).add ((memLp_iv b).const_smul c)
  have h := plancherel hGi hG2
  have hF (s : ℝ) : 𝓕 G s = dk s * (1 + c * ch (s * b)) := by
    have e1 : 𝓕 G s = 𝓕 (iv 0) s + c * 𝓕 (iv b) s := by
      simp only [Real.fourier_eq, hG, Pi.add_apply, Pi.smul_apply]
      have i1 := (Real.fourierIntegral_convergent_iff (μ := volume) s).2 (integrable_iv 0)
      have i2 := (Real.fourierIntegral_convergent_iff (μ := volume) s).2 (integrable_iv b)
      have i3 := integral_add i1 (i2.smul c)
      simp only [Pi.smul_apply] at i3
      rw [integral_smul c, smul_eq_mul] at i3
      refine Eq.trans ?_ i3
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Circle.smul_def, smul_eq_mul]
      ring
    rw [e1, fourier_iv, fourier_iv, mul_zero, show ch 0 = 1 by rw [ch_eq]; simp]
    ring
  have hF2 (s : ℝ) : ‖𝓕 G s‖ₑ ^ 2 =
      ENNReal.ofReal (2 * ‖dk s‖ ^ 2 + 2 * (‖dk s‖ ^ 2 * (c * ch (s * b)).re)) := by
    rw [enorm_sq_eq, hF, norm_mul, mul_pow]
    congr 1
    have h1 : ‖c * ch (s * b)‖ = 1 := by rw [norm_mul, hc, norm_ch, one_mul]
    set w := c * ch (s * b)
    have h2 : ‖1 + w‖ ^ 2 = 2 + 2 * w.re := by
      have h3 : w.re * w.re + w.im * w.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h1]; norm_num
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
      linear_combination h3
    rw [h2]; ring
  have hG3 (x : ℝ) : ‖G x‖ₑ ^ 2 = (Ioc (0 - 1 / 8 : ℝ) (0 + 1 / 8)).indicator (fun _ ↦ 1) x +
      (Ioc (b - 1 / 8 : ℝ) (b + 1 / 8)).indicator (fun _ ↦ 1) x := by
    simp only [hG, Pi.add_apply, Pi.smul_apply, iv]
    by_cases h1 : x ∈ Ioc (0 - 1 / 8 : ℝ) (0 + 1 / 8)
    · have h2 : x ∉ Ioc (b - 1 / 8 : ℝ) (b + 1 / 8) := by
        rintro ⟨h3, h4⟩
        rcases le_abs.1 hb with h | h <;> linarith [h1.1, h1.2]
      simp only [indicator_of_mem h1, indicator_of_notMem h2]; simp
    · by_cases h2 : x ∈ Ioc (b - 1 / 8 : ℝ) (b + 1 / 8)
      · simp only [indicator_of_notMem h1, indicator_of_mem h2]
        simp [← ofReal_norm, hc]
      · simp only [indicator_of_notMem h1, indicator_of_notMem h2]; simp
  have hbd (s : ℝ) : |(c * ch (s * b)).re| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hc, norm_ch, one_mul]
  have hii : Integrable fun s ↦ ‖dk s‖ ^ 2 * (c * ch (s * b)).re := by
    refine integrable_dk_sq.mul_bdd (c := 1) ?_ (Filter.Eventually.of_forall fun s ↦ hbd s)
    exact (Complex.continuous_re.comp (continuous_const.mul
      (continuous_ch.comp (by fun_prop)))).aestronglyMeasurable
  simp only [hF2, hG3] at h
  have hsum : Integrable fun s ↦ 2 * ‖dk s‖ ^ 2 + 2 * (‖dk s‖ ^ 2 * (c * ch (s * b)).re) :=
    (integrable_dk_sq.const_mul 2).add (hii.const_mul 2)
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc),
    lintegral_indicator_const measurableSet_Ioc, lintegral_indicator_const measurableSet_Ioc,
    one_mul, one_mul, Real.volume_Ioc, Real.volume_Ioc, ← ENNReal.ofReal_add (by norm_num)
      (by linarith), ← ofReal_integral_eq_lintegral_ofReal hsum
      (Filter.Eventually.of_forall fun s ↦ ?_)] at h
  · have h0 : ∫ s, (2 * ‖dk s‖ ^ 2 + 2 * (‖dk s‖ ^ 2 * (c * ch (s * b)).re)) =
        2 * (1 / 4) + 2 * ∫ s, ‖dk s‖ ^ 2 * (c * ch (s * b)).re := by
      rw [integral_add (integrable_dk_sq.const_mul 2) (hii.const_mul 2), integral_const_mul,
        integral_const_mul, integral_dk_sq]
    have hpos : 0 ≤ ∫ s, (2 * ‖dk s‖ ^ 2 + 2 * (‖dk s‖ ^ 2 * (c * ch (s * b)).re)) := by
      refine integral_nonneg fun s ↦ ?_
      have := (abs_le.1 (hbd s)).1
      simp only [Pi.zero_apply]
      nlinarith [sq_nonneg ‖dk s‖]
    have h1 := (ENNReal.ofReal_eq_ofReal_iff hpos (by linarith)).1 h
    linarith
  · have := (abs_le.1 (hbd s)).1
    simp only [Pi.zero_apply]
    nlinarith [sq_nonneg ‖dk s‖]

private theorem dW_eq_zero {b : ℝ} (hb : 1 / 4 ≤ |b|) : dW b = 0 := by
  have hi : Integrable fun s ↦ (dw s : ℂ) * ch (s * b) := by
    refine integrable_dw.ofReal.mul_bdd (c := 1) ?_ (Filter.Eventually.of_forall fun s ↦ ?_)
    · exact (continuous_ch.comp (by fun_prop)).aestronglyMeasurable
    · rw [norm_ch]
  have h1 := integral_pair_eq_zero hb (c := 1) (by simp)
  have h2 := integral_pair_eq_zero hb (c := -Complex.I) (by simp)
  refine Complex.ext ?_ ?_
  · have h3 := integral_re hi
    have h4 : (dW b).re = ∫ s, 64 * (‖dk s‖ ^ 2 * (1 * ch (s * b)).re) := by
      refine Eq.trans h3.symm (integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_))
      change ((dw s : ℂ) * ch (s * b)).re = _
      rw [Complex.re_ofReal_mul, dw]; simp only [one_mul]; ring
    rw [h4, integral_const_mul, h1]; simp
  · have h3 := integral_im hi
    have h4 : (dW b).im = ∫ s, 64 * (‖dk s‖ ^ 2 * (-Complex.I * ch (s * b)).re) := by
      refine Eq.trans h3.symm (integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_))
      change ((dw s : ℂ) * ch (s * b)).im = _
      rw [Complex.im_ofReal_mul, dw]
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im]; ring
    rw [h4, integral_const_mul, h2]; simp

/-- The space-time weight at scale `A`. -/
private def W3 (A : ℝ) (y : ℂ × ℝ) : ℝ := dw (y.1.re / A) * dw (y.1.im / A) * dw (y.2 / A)

/-- The space-time box of half side `A`. -/
private def bx (A : ℝ) : Set (ℂ × ℝ) := {y | |y.1.re| ≤ A ∧ |y.1.im| ≤ A ∧ |y.2| ≤ A}

private theorem one_le_W3 {A : ℝ} (hA : 0 < A) {y : ℂ × ℝ} (hy : y ∈ bx A) : 1 ≤ W3 A y := by
  have h (s : ℝ) (hs : |s| ≤ A) : 1 ≤ dw (s / A) :=
    one_le_dw (by rw [abs_div, abs_of_pos hA]; exact (div_le_one hA).2 hs)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (h _ hy.1) (h _ hy.2.1)) (h _ hy.2.2)

private theorem integrable_W3 {A : ℝ} (hA : 0 < A) : Integrable (W3 A) := by
  have h1 : Integrable fun s : ℝ ↦ dw (s / A) := integrable_dw.comp_div hA.ne'
  have h2 : Integrable fun q : ℝ × ℝ ↦ dw (q.1 / A) * dw (q.2 / A) := h1.mul_prod h1
  have h3 : Integrable fun q : ℂ ↦ dw (q.re / A) * dw (q.im / A) :=
    (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding).2 h2
  exact h3.mul_prod h1

private theorem integral_scaled {A : ℝ} (hA : 0 < A) (b : ℝ) :
    ∫ s, (dw (s / A) : ℂ) * ch (s * b) = A * dW (A * b) := by
  have h := Measure.integral_comp_div (fun s : ℝ ↦ (dw s : ℂ) * ch (s * (A * b))) A
  rw [abs_of_pos hA] at h
  rw [dW, ← Complex.real_smul, ← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only
  congr 2
  field_simp

/-- The transform of the space-time weight. -/
private theorem integral_W3 {A : ℝ} (hA : 0 < A) (z : ℂ × ℝ) :
    ∫ y, (W3 A y : ℂ) * ch (y.2 * z.2 + ⟪y.1, z.1⟫) =
      A ^ 3 * (dW (A * z.1.re) * dW (A * z.1.im) * dW (A * z.2)) := by
  have h1 : ∫ q : ℂ, ((dw (q.re / A) : ℂ) * dw (q.im / A)) * ch ⟪q, z.1⟫ =
      (A * dW (A * z.1.re)) * (A * dW (A * z.1.im)) := by
    have h2 := Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun q : ℝ × ℝ ↦ ((dw (q.1 / A) : ℂ) * ch (q.1 * z.1.re)) *
        ((dw (q.2 / A) : ℂ) * ch (q.2 * z.1.im)))
    rw [← integral_scaled hA, ← integral_scaled hA, ← integral_prod_mul]
    refine Eq.trans ?_ h2
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    simp only [Complex.measurableEquivRealProd_apply]
    have h3 : ⟪q, z.1⟫ = q.re * z.1.re + q.im * z.1.im := by
      rw [Complex.inner]; simp; ring
    rw [h3, ch_add]; ring
  calc _ = ∫ y : ℂ × ℝ, (((dw (y.1.re / A) : ℂ) * dw (y.1.im / A)) * ch ⟪y.1, z.1⟫) *
        ((dw (y.2 / A) : ℂ) * ch (y.2 * z.2)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        simp only [W3, ch_add]; push_cast; ring
    _ = _ := by
        rw [Measure.volume_eq_prod, integral_prod_mul (fun q : ℂ ↦
          ((dw (q.re / A) : ℂ) * dw (q.im / A)) * ch ⟪q, z.1⟫)
          (fun s : ℝ ↦ (dw (s / A) : ℂ) * ch (s * z.2)), h1, integral_scaled hA]
        ring

/-- Almost orthogonality on a box for a finite family of frequencies. -/
private theorem integral_box_sq_le {ι : Type*} (s : Finset ι) (b : ι → ℂ) (ζ : ι → ℂ × ℝ) {A M : ℝ}
    (hA : 0 < A)
    (hc : ∀ i ∈ s, ∀ t ⊆ s, (∀ j ∈ t, |A * (ζ i - ζ j).1.re| < 1 / 4 ∧
      |A * (ζ i - ζ j).1.im| < 1 / 4 ∧ |A * (ζ i - ζ j).2| < 1 / 4) → (t.card : ℝ) ≤ M) :
    ∫ y in bx A, ‖∑ i ∈ s, b i * ch (y.2 * (ζ i).2 + ⟪y.1, (ζ i).1⟫)‖ ^ 2 ≤
      16 ^ 3 * A ^ 3 * M * ∑ i ∈ s, ‖b i‖ ^ 2 := by
  classical
  set e : ι → ℂ × ℝ → ℂ := fun i y ↦ ch (y.2 * (ζ i).2 + ⟪y.1, (ζ i).1⟫) with he
  have hec (i : ι) : Continuous (e i) := continuous_ch.comp (by fun_prop)
  have hen (i : ι) (y : ℂ × ℝ) : ‖e i y‖ = 1 := norm_ch _
  set G : ℂ × ℝ → ℂ := fun y ↦ ∑ i ∈ s, b i * e i y with hG
  have hGc : Continuous G := by
    refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hec i)
  have hGb (y : ℂ × ℝ) : ‖G y‖ ≤ ∑ i ∈ s, ‖b i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
    rw [norm_mul, hen, mul_one]
  have hWi := integrable_W3 hA
  have hint : Integrable fun y ↦ W3 A y * ‖G y‖ ^ 2 := by
    refine hWi.mul_bdd (c := (∑ i ∈ s, ‖b i‖) ^ 2) (hGc.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact hGb y
  have hW0 (y : ℂ × ℝ) : 0 ≤ W3 A y :=
    mul_nonneg (mul_nonneg (dw_nonneg _) (dw_nonneg _)) (dw_nonneg _)
  have hbm : MeasurableSet (bx A) := by
    have m1 : Measurable fun y : ℂ × ℝ ↦ |y.1.re| := Continuous.measurable (by fun_prop)
    have m2 : Measurable fun y : ℂ × ℝ ↦ |y.1.im| := Continuous.measurable (by fun_prop)
    have m3 : Measurable fun y : ℂ × ℝ ↦ |y.2| := Continuous.measurable (by fun_prop)
    exact (measurableSet_le m1 measurable_const).inter
      ((measurableSet_le m2 measurable_const).inter (measurableSet_le m3 measurable_const))
  have hle : ∫ y in bx A, ‖G y‖ ^ 2 ≤ ∫ y, W3 A y * ‖G y‖ ^ 2 := by
    rw [← integral_indicator hbm]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y ↦
      indicator_nonneg (fun _ _ ↦ by positivity) _) hint (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ bx A
    · simp only [indicator_of_mem hy]
      exact le_mul_of_one_le_left (by positivity) (one_le_W3 hA hy)
    · simp only [indicator_of_notMem hy]
      exact mul_nonneg (hW0 y) (by positivity)
  set V : ι → ι → ℂ := fun i j ↦ dW (A * (ζ i - ζ j).1.re) * dW (A * (ζ i - ζ j).1.im) *
    dW (A * (ζ i - ζ j).2) with hV
  have hexp : ((∫ y, W3 A y * ‖G y‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, b i * conj (b j) * (A ^ 3 * V i j) := by
    rw [← integral_complex_ofReal]
    calc _ = ∫ y, ∑ i ∈ s, ∑ j ∈ s, b i * conj (b j) *
          ((W3 A y : ℂ) * ch (y.2 * (ζ i - ζ j).2 + ⟪y.1, (ζ i - ζ j).1⟫)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          simp only
          have h1 : ((‖G y‖ ^ 2 : ℝ) : ℂ) = G y * conj (G y) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [Complex.ofReal_mul, h1, hG]
          simp only []
          rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have h2 : ch (y.2 * (ζ i - ζ j).2 + ⟪y.1, (ζ i - ζ j).1⟫) = e i y * conj (e j y) := by
            simp only [he]
            rw [conj_ch, ← ch_add]
            congr 1
            simp only [Prod.snd_sub, Prod.fst_sub, inner_sub_right]
            ring
          rw [h2, map_mul]; ring
      _ = _ := by
          have hi (i j : ι) : Integrable fun y : ℂ × ℝ ↦ b i * conj (b j) *
              ((W3 A y : ℂ) * ch (y.2 * (ζ i - ζ j).2 + ⟪y.1, (ζ i - ζ j).1⟫)) := by
            refine Integrable.const_mul ?_ _
            refine hWi.ofReal.mul_bdd (c := 1) ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
            · exact (continuous_ch.comp (by fun_prop)).aestronglyMeasurable
            · rw [norm_ch]
          rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finsetSum _ fun j _ ↦ hi i j]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul, integral_W3 hA]
  let Cl (i j : ι) : Prop := |A * (ζ i - ζ j).1.re| < 1 / 4 ∧
      |A * (ζ i - ζ j).1.im| < 1 / 4 ∧ |A * (ζ i - ζ j).2| < 1 / 4
  have hVb (i j : ι) : ‖V i j‖ ≤ if Cl i j then 16 ^ 3 else 0 := by
    by_cases h : Cl i j
    · rw [ite_eq_left h, hV]
      simp only [norm_mul]
      calc _ ≤ (16 : ℝ) * 16 * 16 := by gcongr <;> exact norm_dW_le _
        _ = _ := by norm_num
    · rw [ite_eq_right h]
      have h' : V i j = 0 := by
        simp only [Cl, not_and_or, not_lt] at h
        simp only [hV]
        rcases h with h | h | h <;> rw [dW_eq_zero h] <;> simp
      simp [h']
  have hCls (i j : ι) : Cl i j ↔ Cl j i := by
    have : ζ i - ζ j = -(ζ j - ζ i) := by ring
    simp only [Cl]
    rw [this]
    simp only [Prod.fst_neg, Prod.snd_neg, Complex.neg_re, Complex.neg_im, mul_neg, abs_neg]
  have hrow (i : ι) (hi : i ∈ s) : ((s.filter (Cl i)).card : ℝ) ≤ M :=
    hc i hi _ (Finset.filter_subset _ _) fun j hj ↦ (Finset.mem_filter.1 hj).2
  refine hle.trans ?_
  have h0 : 0 ≤ ∫ y, W3 A y * ‖G y‖ ^ 2 :=
    integral_nonneg fun y ↦ mul_nonneg (hW0 y) (by positivity)
  calc _ = ‖((∫ y, W3 A y * ‖G y‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg h0]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖b i‖ * ‖b j‖ * (A ^ 3 * if Cl i j then 16 ^ 3 else 0) := by
        rw [hexp]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
        rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hA.le]
        gcongr
        exact hVb i j
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (16 ^ 3 * A ^ 3 / 2 * (‖b i‖ ^ 2 * if Cl i j then 1 else 0) +
          16 ^ 3 * A ^ 3 / 2 * (‖b j‖ ^ 2 * if Cl i j then 1 else 0)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs with h
        · have h3 : ‖b i‖ * ‖b j‖ ≤ (‖b i‖ ^ 2 + ‖b j‖ ^ 2) / 2 := by
            nlinarith [sq_nonneg (‖b i‖ - ‖b j‖)]
          calc _ ≤ (‖b i‖ ^ 2 + ‖b j‖ ^ 2) / 2 * (A ^ 3 * 16 ^ 3) := by gcongr
            _ = _ := by ring
        · simp
    _ = 16 ^ 3 * A ^ 3 / 2 * (∑ i ∈ s, ‖b i‖ ^ 2 * (s.filter (Cl i)).card) +
          16 ^ 3 * A ^ 3 / 2 * (∑ j ∈ s, ‖b j‖ ^ 2 * (s.filter (Cl j)).card) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 2
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_boole]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_boole]
          congr 3
          exact Finset.filter_congr fun i _ ↦ hCls i j
    _ ≤ 16 ^ 3 * A ^ 3 / 2 * (∑ i ∈ s, ‖b i‖ ^ 2 * M) +
          16 ^ 3 * A ^ 3 / 2 * (∑ j ∈ s, ‖b j‖ ^ 2 * M) := by
        gcongr with i hi j hj
        · exact hrow i hi
        · exact hrow j hj
    _ = _ := by rw [← Finset.sum_mul]; ring

section pt
variable {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ}

private theorem Adm.abs_phi_sub_le (hA : Adm φ p P) {a b : ℂ} {K : ℝ}
    (hK : ‖a‖ + ‖b - a‖ ≤ K) (hK4 : K < 4) :
    |φ b - φ a| ≤ 101 / 100 * K * ‖b - a‖ := by
  have hK0 : 0 ≤ K := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hK
  have hin {x : ℂ} (hx : x ∈ Metric.closedBall (0 : ℂ) K) : ‖x‖ ≤ K := by simpa using hx
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := φ)
    (f' := fun ξ ↦ innerSL ℝ (p ξ)) (C := 101 / 100 * K) (s := Metric.closedBall (0 : ℂ) K)
    (x := a) (y := b)
    (fun x hx ↦ (hA.dφ x ((hin hx).trans_lt hK4)).hasFDerivWithinAt) (fun x hx ↦ by
      rw [innerSL_apply_norm]
      have h1 := hA.norm_p_sub_le' (a := 0) (b := x) (by simp) ((hin hx).trans_lt hK4)
      rw [hA.h0, sub_zero, sub_zero] at h1
      exact h1.trans (by gcongr; exact hin hx)) (convex_closedBall 0 K)
    (by simpa using (le_add_of_nonneg_right (norm_nonneg _)).trans hK)
    (by
      have : ‖b‖ ≤ ‖a‖ + ‖b - a‖ := by
        have := norm_add_le a (b - a); rwa [add_sub_cancel] at this
      simpa using this.trans hK)
  simpa [Real.norm_eq_abs] using h

/-- The frequency of a cell. -/
private def fq (φ : ℂ → ℝ) (n : ℕ) (i : ℤ × ℤ) : ℂ × ℝ := (gc n i, φ (gc n i))

/-- The number of close pair sums over two separated parts of a strip. -/
private theorem card_energy_le (hA : Adm φ p P) {n : ℕ} (hn : 0 < n) {s s₁ s₂ : Finset (ℤ × ℤ)}
    (hs : s ⊆ Gd n) (h₁ : s₁ ⊆ s) (h₂ : s₂ ⊆ s) {u : ℂ} (hu : ‖u‖ = 1) {C₂ C₁ m : ℝ}
    (hC₂ : 0 ≤ C₂) (hC₁ : 0 ≤ C₁) (hm : 0 < m)
    (hstr : ∀ i ∈ s, ∀ j ∈ s, |dt u (p (gc n i) - p (gc n j))| ≤ C₂ / n)
    (hsep : ∀ i ∈ s₁, ∀ j ∈ s₂, 1 / m ≤ ‖gc n i - gc n j‖)
    {i : (ℤ × ℤ) × (ℤ × ℤ)} (hi : i ∈ s₁ ×ˢ s₂) {t : Finset ((ℤ × ℤ) × (ℤ × ℤ))}
    (ht : t ⊆ s₁ ×ˢ s₂)
    (hc : ∀ j ∈ t, |(gc n i.1 + gc n i.2 - (gc n j.1 + gc n j.2)).re| ≤ C₁ / n ∧
      |(gc n i.1 + gc n i.2 - (gc n j.1 + gc n j.2)).im| ≤ C₁ / n ∧
      |φ (gc n i.1) + φ (gc n i.2) - (φ (gc n j.1) + φ (gc n j.2))| ≤ C₁ / n) :
    (t.card : ℝ) ≤ (2 * ((20 * C₁ + 40 * C₂) * m) + 1) * (2 * C₂ + 1) * (2 * C₁ + 1) ^ 2 := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set ρ := (20 * C₁ + 40 * C₂) * m with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hsn {i : ℤ × ℤ} (hi : i ∈ s) : ‖gc n i‖ ≤ 1 := gc_norm hn (hs hi)
  have hi1 := h₁ (Finset.mem_product.1 hi).1
  have hi2 := h₂ (Finset.mem_product.1 hi).2
  -- the first members are close because the second members stay away from them
  have hclose : ∀ j ∈ t, ‖gc n i.1 - gc n j.1‖ ≤ ρ / n := by
    intro j hj
    have hj1 := h₁ (Finset.mem_product.1 (ht hj)).1
    have hj2 := h₂ (Finset.mem_product.1 (ht hj)).2
    have hfar := hsep _ (Finset.mem_product.1 hi).1 _ (Finset.mem_product.1 (ht hj)).2
    obtain ⟨c1, c2, c3⟩ := hc j hj
    have he := hA.energy hu (hsn hi1) (hsn hj1) (hsn hj2) (show 0 ≤ C₂ / n by positivity)
      (hstr _ hi1 _ hj1) (hstr _ hi1 _ hj2)
    set a := gc n i.1
    set a' := gc n i.2
    set b := gc n j.1
    set b' := gc n j.2
    have h1 : ‖(b + b' - a) - a'‖ ≤ 2 * C₁ / n := by
      have h2 := Complex.norm_le_abs_re_add_abs_im (a + a' - (b + b'))
      rw [show (b + b' - a) - a' = -(a + a' - (b + b')) by ring, norm_neg]
      refine h2.trans ((add_le_add c1 c2).trans (le_of_eq (by ring)))
    have hbd : ‖b + b' - a‖ ≤ 3 := by
      have h3 := norm_sub_le (b + b') a
      have h4 := norm_add_le b b'
      linarith [hsn hi1, hsn hj1, hsn hj2]
    have h2 : |φ (b + b' - a) - φ a'| ≤ 9 * C₁ / n := by
      rcases le_total ‖(b + b' - a) - a'‖ (5 / 2) with h | h
      · have h5 := hA.abs_phi_sub_le (a := a') (b := b + b' - a)
          (K := 7 / 2) (by linarith [hsn hi2]) (by norm_num)
        calc _ ≤ _ := h5
          _ ≤ 101 / 100 * (7 / 2) * (2 * C₁ / n) := by gcongr
          _ = 707 / 100 * (C₁ / n) := by ring
          _ ≤ 9 * (C₁ / n) := by gcongr; norm_num
          _ = _ := by ring
      · have h7 : |φ (b + b' - a) - φ a'| ≤ 101 / 100 * 3 * 3 + 101 / 100 * 1 * 1 := by
          have g1 := hA.abs_phi_sub_le (a := 0) (b := b + b' - a)
            (K := 3) (by simpa using hbd) (by norm_num)
          have g2 := hA.abs_phi_sub_le (a := 0) (b := a')
            (K := 1) (by simpa using hsn hi2) (by norm_num)
          have g3 := abs_sub_le (φ (b + b' - a)) (φ 0) (φ a')
          rw [abs_sub_comm (φ 0)] at g3
          rw [sub_zero] at g1 g2
          have g4 := hsn hi2
          linarith
        have h8 : 5 / 4 ≤ C₁ / n := by
          have : 2 * C₁ / n = 2 * (C₁ / n) := by ring
          linarith
        have h9 : 9 * C₁ / n = 9 * (C₁ / n) := by ring
        rw [h9]; linarith
    have h3 : |φ a + φ (b + b' - a) - φ b - φ b'| ≤ 10 * C₁ / n := by
      have h4 := abs_add_le (φ a + φ a' - (φ b + φ b')) (φ (b + b' - a) - φ a')
      rw [show φ a + φ a' - (φ b + φ b') + (φ (b + b' - a) - φ a') =
        φ a + φ (b + b' - a) - φ b - φ b' by ring] at h4
      have h5 : 10 * C₁ / n = C₁ / n + 9 * C₁ / n := by ring
      linarith
    have h6 : 2 * (10 * C₁ / n) + 40 * (C₂ / n) = ρ / n * (1 / m) := by
      rw [hρ]; field_simp; ring
    have h7 : ‖a - b‖ * (1 / m) ≤ ρ / n * (1 / m) := by
      calc _ ≤ ‖a - b‖ * ‖a - b'‖ := by gcongr
        _ ≤ _ := by rw [← h6]; linarith
    exact le_of_mul_le_mul_right h7 (by positivity)
  have hTs : t.image Prod.fst ⊆ s := fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact h₁ (Finset.mem_product.1 (ht hj)).1
  have h1 : ((t.image Prod.fst).card : ℝ) ≤ (2 * ρ + 1) * (2 * C₂ + 1) := by
    refine card_strip_le hA hn (hTs.trans hs) hu hC₂ (by positivity)
      (fun x hx y hy ↦ hstr x (hTs hx) y (hTs hy)) fun x hx y hy ↦ ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hy
    have h4 := norm_sub_le_norm_sub_add_norm_sub (gc n j.1) (gc n i.1) (gc n j'.1)
    rw [norm_sub_rev (gc n j.1) (gc n i.1)] at h4
    calc _ ≤ _ := h4
      _ ≤ ρ / n + ρ / n := add_le_add (hclose j hj) (hclose j' hj')
      _ = _ := by ring
  have h2 (a : ℤ × ℤ) : ((t.filter fun j ↦ j.1 = a).card : ℝ) ≤ (2 * C₁ + 1) ^ 2 := by
    have h3 : (t.filter fun j ↦ j.1 = a).card =
        ((t.filter fun j ↦ j.1 = a).image Prod.snd).card := by
      refine (Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_).symm
      exact Prod.ext ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm) hxy
    have hdiff : ∀ x ∈ (t.filter fun j ↦ j.1 = a).image Prod.snd,
        ∀ y ∈ (t.filter fun j ↦ j.1 = a).image Prod.snd,
        |(x.1 : ℝ) - y.1| ≤ 2 * C₁ ∧ |(x.2 : ℝ) - y.2| ≤ 2 * C₁ := by
      intro x hx y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨hjt, hja⟩ := Finset.mem_filter.1 hj
      obtain ⟨hjt', hja'⟩ := Finset.mem_filter.1 hj'
      obtain ⟨c1, c2, -⟩ := hc j hjt
      obtain ⟨d1, d2, -⟩ := hc j' hjt'
      rw [hja] at c1 c2
      rw [hja'] at d1 d2
      rw [Complex.sub_re, Complex.add_re, Complex.add_re] at c1 d1
      rw [Complex.sub_im, Complex.add_im, Complex.add_im] at c2 d2
      have h2C : 2 * C₁ = n * (C₁ / n + C₁ / n) := by field_simp; ring
      constructor
      · rw [← gc_sub_re hn, abs_mul, abs_of_pos hn', h2C]
        gcongr
        rw [abs_le] at c1 d1 ⊢
        constructor <;> linarith [c1.1, c1.2, d1.1, d1.2]
      · rw [← gc_sub_im hn, abs_mul, abs_of_pos hn', h2C]
        gcongr
        rw [abs_le] at c2 d2 ⊢
        constructor <;> linarith [c2.1, c2.2, d2.1, d2.2]
    rw [h3, sq]
    exact card_pair_le (by positivity) (by positivity) (fun x hx y hy ↦ (hdiff x hx y hy).1)
      fun x hx y hy _ ↦ (hdiff x hx y hy).2
  rw [Finset.card_eq_sum_card_image Prod.fst t]
  push_cast
  calc _ ≤ ∑ _a ∈ t.image Prod.fst, (2 * C₁ + 1) ^ 2 := Finset.sum_le_sum fun a _ ↦ h2 a
    _ = (t.image Prod.fst).card * (2 * C₁ + 1) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

/-- The local bilinear estimate for exponential sums over two separated parts of a strip. -/
private theorem integral_pair_sq_le (hA : Adm φ p P) {n : ℕ} (hn : 0 < n) {s s₁ s₂ : Finset (ℤ × ℤ)}
    (hs : s ⊆ Gd n) (h₁ : s₁ ⊆ s) (h₂ : s₂ ⊆ s) {u : ℂ} (hu : ‖u‖ = 1) {C₂ κ m : ℝ}
    (hC₂ : 0 ≤ C₂) (hκ : 0 < κ) (hm : 0 < m)
    (hstr : ∀ i ∈ s, ∀ j ∈ s, |dt u (p (gc n i) - p (gc n j))| ≤ C₂ / n)
    (hsep : ∀ i ∈ s₁, ∀ j ∈ s₂, 1 / m ≤ ‖gc n i - gc n j‖) (a : ℤ × ℤ → ℂ) :
    ∫ y in bx (κ * n), (‖∑ i ∈ s₁, a i * ch (y.2 * (fq φ n i).2 + ⟪y.1, (fq φ n i).1⟫)‖ *
        ‖∑ i ∈ s₂, a i * ch (y.2 * (fq φ n i).2 + ⟪y.1, (fq φ n i).1⟫)‖) ^ 2 ≤
      16 ^ 3 * (κ * n) ^ 3 * ((2 * ((20 * (4 * κ)⁻¹ + 40 * C₂) * m) + 1) * (2 * C₂ + 1) *
        (2 * (4 * κ)⁻¹ + 1) ^ 2) * ((∑ i ∈ s₁, ‖a i‖ ^ 2) * ∑ i ∈ s₂, ‖a i‖ ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := integral_box_sq_le (s₁ ×ˢ s₂) (fun q ↦ a q.1 * a q.2)
    (fun q ↦ fq φ n q.1 + fq φ n q.2) (A := κ * n)
    (M := (2 * ((20 * (4 * κ)⁻¹ + 40 * C₂) * m) + 1) * (2 * C₂ + 1) *
        (2 * (4 * κ)⁻¹ + 1) ^ 2) (by positivity) (by
      intro i hi t ht hc
      refine card_energy_le hA hn hs h₁ h₂ hu hC₂ (show 0 ≤ (4 * κ)⁻¹ by positivity) hm hstr hsep
        hi ht fun j hj ↦ ?_
      obtain ⟨c1, c2, c3⟩ := hc j hj
      have key (x : ℝ) (hx : |κ * n * x| < 1 / 4) : |x| ≤ (4 * κ)⁻¹ / n := by
        rw [abs_mul, abs_of_pos (by positivity)] at hx
        rw [le_div_iff₀ hn', ← mul_le_mul_iff_right₀ hκ]
        have : κ * (4 * κ)⁻¹ = 1 / 4 := by field_simp
        rw [this]; nlinarith
      exact ⟨key _ c1, key _ c2, key _ c3⟩)
  have h2 : ∑ q ∈ s₁ ×ˢ s₂, ‖a q.1 * a q.2‖ ^ 2 =
      (∑ i ∈ s₁, ‖a i‖ ^ 2) * ∑ i ∈ s₂, ‖a i‖ ^ 2 := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
    simp only [norm_mul, mul_pow]
  rw [h2] at h
  refine le_trans (le_of_eq ?_) h
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only
  rw [← norm_mul, Finset.sum_mul_sum, Finset.sum_product]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h3 : y.2 * (fq φ n i + fq φ n j).2 + ⟪y.1, (fq φ n i + fq φ n j).1⟫ =
      (y.2 * (fq φ n i).2 + ⟪y.1, (fq φ n i).1⟫) + (y.2 * (fq φ n j).2 + ⟪y.1, (fq φ n j).1⟫) := by
    rw [Prod.snd_add, Prod.fst_add, inner_add_right]; ring
  rw [h3, ch_add (y.2 * (fq φ n i).2 + ⟪y.1, (fq φ n i).1⟫)]
  exact mul_mul_mul_comm _ _ _ _

/-- A triple of cells whose normals span a parallelogram that is robustly nondegenerate. -/
private def Tr (p : ℂ → ℂ) (n : ℕ) (i j k : ℤ × ℤ) : Prop :=
  ∃ D : ℝ, 1 / n ≤ D ∧ ‖p (gc n j) - p (gc n i)‖ ≤ D ∧ ‖p (gc n k) - p (gc n i)‖ ≤ D ∧
    32 * D / n ≤ |dt (p (gc n j) - p (gc n i)) (p (gc n k) - p (gc n i))|

/-- A family of cells contains a robustly nondegenerate triple or lies in a thin strip. -/
private theorem strip_or_triple (p : ℂ → ℂ) {n : ℕ} (hn : 0 < n) (s : Finset (ℤ × ℤ)) :
    (∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, Tr p n i j k) ∨
      ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i ∈ s, ∀ j ∈ s, |dt u (p (gc n i) - p (gc n j))| ≤ 64 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact Or.inr ⟨1, by simp, by simp⟩
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image (s ×ˢ s)
    (fun q ↦ ‖p (gc n q.2) - p (gc n q.1)‖) (hne.product hne)
  obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
  set v := p (gc n q.2) - p (gc n q.1) with hv
  rcases lt_or_ge ‖v‖ (1 / n) with hsm | hbig
  · refine Or.inr ⟨1, by simp, fun i hi j hj ↦ ?_⟩
    have h1 := hmax (j, i) (Finset.mem_product.2 ⟨hj, hi⟩)
    have h2 := abs_dt_le 1 (p (gc n i) - p (gc n j))
    rw [norm_one, one_mul] at h2
    have h3 : (1 : ℝ) / n ≤ 64 / n := by gcongr; norm_num
    exact h2.trans (h1.trans (hsm.le.trans h3))
  by_cases hT : ∃ k ∈ s, 32 * ‖v‖ / n ≤ |dt v (p (gc n k) - p (gc n q.1))|
  · obtain ⟨k, hk, hk2⟩ := hT
    exact Or.inl ⟨q.1, hq1, q.2, hq2, k, hk, ‖v‖, hbig, le_rfl,
      hmax (q.1, k) (Finset.mem_product.2 ⟨hq1, hk⟩), hk2⟩
  · push Not at hT
    have hv0 : 0 < ‖v‖ := lt_of_lt_of_le (by positivity) hbig
    refine Or.inr ⟨((‖v‖⁻¹ : ℝ) : ℂ) * v, ?_, fun i hi j hj ↦ ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hv0.ne']
    · have h1 : dt (((‖v‖⁻¹ : ℝ) : ℂ) * v) (p (gc n i) - p (gc n j)) =
          ‖v‖⁻¹ * (dt v (p (gc n i) - p (gc n q.1)) - dt v (p (gc n j) - p (gc n q.1))) := by
        simp only [dt, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im]
        ring
      rw [h1, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ hv0]
      refine (abs_sub _ _).trans ((add_le_add (hT i hi).le (hT j hj).le).trans (le_of_eq ?_))
      ring_nf

end pt

private theorem bx_eq (A : ℝ) : bx A = box 0 A ×ˢ Icc (-A) A := by
  ext y
  simp only [bx, box, mem_ofPred_eq, sub_zero, mem_prod, mem_Icc, abs_le, and_assoc]

private theorem measurableSet_bx (A : ℝ) : MeasurableSet (bx A) := by
  rw [bx_eq]; exact (measurableSet_box 0 A).prod measurableSet_Icc

private theorem volume_bx {A : ℝ} (hA : 0 ≤ A) : volume (bx A) = ENNReal.ofReal (8 * A ^ 3) := by
  have h1 : volume (box 0 A) = ENNReal.ofReal (4 * A ^ 2) := by
    rw [box_eq, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by simp; linarith)]
    congr 1
    simp
    ring
  rw [bx_eq, Measure.volume_eq_prod, Measure.prod_prod, h1, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The exponential sum over a finite family of cells. -/
private def Sm (φ : ℂ → ℝ) (n : ℕ) (s : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) (y : ℂ × ℝ) : ℂ :=
  ∑ i ∈ s, a i * ch (y.2 * (fq φ n i).2 + ⟪y.1, (fq φ n i).1⟫)

private theorem norm_Sm_le (φ : ℂ → ℝ) (n : ℕ) (s : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) (y : ℂ × ℝ) :
    ‖Sm φ n s a y‖ ≤ ∑ i ∈ s, ‖a i‖ := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [norm_mul, norm_ch, mul_one]

private theorem continuous_Sm (φ : ℂ → ℝ) (n : ℕ) (s : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) :
    Continuous (Sm φ n s a) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_ch.comp (by fun_prop))

private theorem card_Gd (n : ℕ) : ((Gd n).card : ℝ) = (n : ℝ) ^ 2 := by
  simp [Gd, Finset.card_product, sq]

private theorem integrableOn_bx {F : ℂ × ℝ → ℝ} (hF : Continuous F) {A B : ℝ} (hA : 0 ≤ A)
    (hB : ∀ y, ‖F y‖ ≤ B) : IntegrableOn F (bx A) := by
  refine Measure.integrableOn_of_bounded (M := B) ?_ hF.aestronglyMeasurable
    (Filter.Eventually.of_forall hB)
  rw [volume_bx hA]; exact ENNReal.ofReal_ne_top

/-- Interpolation between a square and a constant. -/
private theorem rpow_le_sq {r x E : ℝ} (hr : 0 ≤ r) (hr2 : r ≤ 2) (hx : 0 ≤ x) (hE : 0 < E) :
    x ^ r ≤ E ^ (r - 2) * x ^ 2 + E ^ r := by
  rcases le_total x E with h | h
  · have h1 : x ^ r ≤ E ^ r := Real.rpow_le_rpow hx h hr
    have h2 : 0 ≤ E ^ (r - 2) * x ^ 2 := by positivity
    linarith
  · have hx0 : 0 < x := hE.trans_le h
    have h1 : x ^ r = x ^ (r - 2) * x ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
      congr 1
      push_cast; ring
    have h2 : x ^ (r - 2) ≤ E ^ (r - 2) := Real.rpow_le_rpow_of_nonpos hE h (by linarith)
    have h3 : 0 ≤ E ^ r := by positivity
    have h4 : x ^ (r - 2) * x ^ 2 ≤ E ^ (r - 2) * x ^ 2 := by gcongr
    rw [h1]; linarith

private theorem add_rpow_le {γ x y : ℝ} (hγ : 0 ≤ γ) (hγ4 : γ ≤ 4) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ γ ≤ 16 * (x ^ γ + y ^ γ) := by
  have h16 : (2 : ℝ) ^ γ ≤ 16 := by
    calc (2 : ℝ) ^ γ ≤ 2 ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ4
      _ = 16 := by norm_num
  have key {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ≤ v) :
      (u + v) ^ γ ≤ 16 * (u ^ γ + v ^ γ) := by
    calc (u + v) ^ γ ≤ (2 * v) ^ γ := Real.rpow_le_rpow (by positivity) (by linarith) hγ
      _ = 2 ^ γ * v ^ γ := Real.mul_rpow (by norm_num) hv
      _ ≤ 16 * v ^ γ := by gcongr
      _ ≤ _ := by have : 0 ≤ u ^ γ := by positivity
                  linarith
  rcases le_total x y with h | h
  · exact key hx hy h
  · rw [add_comm x, add_comm (x ^ _)]; exact key hy hx h

/-- The constant of the bilinear strip count for coarse cells of side `1 / m`. -/
private def cM (m : ℝ) : ℝ := (2 * ((20 * (4 * (1 / 128 : ℝ))⁻¹ + 40 * 64) * m) + 1) *
    (2 * 64 + 1) *
  (2 * (4 * (1 / 128 : ℝ))⁻¹ + 1) ^ 2

private theorem cM_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ cM m := by unfold cM; positivity

/-- The bilinear estimate for sums over two separated parts of a strip. -/
private theorem integral_pair_le {γ : ℝ} (hγ : 2 ≤ γ) (hγ4 : γ ≤ 4) {φ : ℂ → ℝ} {p : ℂ → ℂ}
    {P : ℂ → ℂ →L[ℝ] ℂ} (hA : Adm φ p P) {n : ℕ} (hn : 0 < n) {s s₁ s₂ : Finset (ℤ × ℤ)}
    (hs : s ⊆ Gd n) (h₁ : s₁ ⊆ s) (h₂ : s₂ ⊆ s) {u : ℂ} (hu : ‖u‖ = 1) {m : ℝ} (hm : 0 < m)
    (hstr : ∀ i ∈ s, ∀ j ∈ s, |dt u (p (gc n i) - p (gc n j))| ≤ 64 / n)
    (hsep : ∀ i ∈ s₁, ∀ j ∈ s₂, 1 / m ≤ ‖gc n i - gc n j‖) (a : ℤ × ℤ → ℂ)
    (hne : 0 < ∑ i ∈ s, ‖a i‖ ^ 2) :
    ∫ y in bx (1 / 128 * n), (‖Sm φ n s₁ a y‖ * ‖Sm φ n s₂ a y‖) ^ (γ / 2) ≤
      8 * (1 / 128 * n) ^ 3 * ((512 * cM m + 1) * 387 * (n : ℝ) ^ (γ / 2 - 1) *
        ∑ i ∈ s, ‖a i‖ ^ γ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcM := cM_nonneg hm.le
  set E := ∑ i ∈ s, ‖a i‖ ^ 2 with hE
  set V : ℝ := 8 * (1 / 128 * n) ^ 3 with hV
  have hV0 : 0 ≤ V := by positivity
  set F : ℂ × ℝ → ℝ := fun y ↦ ‖Sm φ n s₁ a y‖ * ‖Sm φ n s₂ a y‖ with hF
  have hF0 (y : ℂ × ℝ) : 0 ≤ F y := by positivity
  have hFc : Continuous F := (continuous_Sm φ n s₁ a).norm.mul (continuous_Sm φ n s₂ a).norm
  set b := (∑ i ∈ s₁, ‖a i‖) * ∑ i ∈ s₂, ‖a i‖ with hb
  have hFb (y : ℂ × ℝ) : F y ≤ b := by
    have := norm_Sm_le φ n s₁ a y
    have := norm_Sm_le φ n s₂ a y
    simp only [hF, hb]; gcongr
  have hle1 : ∑ i ∈ s₁, ‖a i‖ ^ 2 ≤ E :=
    Finset.sum_le_sum_of_subset_of_nonneg h₁ fun i _ _ ↦ by positivity
  have hle2 : ∑ i ∈ s₂, ‖a i‖ ^ 2 ≤ E :=
    Finset.sum_le_sum_of_subset_of_nonneg h₂ fun i _ _ ↦ by positivity
  have h2 : ∫ y in bx (1 / 128 * n), F y ^ 2 ≤ 512 * V * cM m * E ^ 2 := by
    have h := integral_pair_sq_le hA hn hs h₁ h₂ hu (by norm_num : (0 : ℝ) ≤ 64)
      (by norm_num : (0 : ℝ) < 1 / 128) hm hstr hsep a
    refine le_trans h ?_
    rw [← cM]
    calc _ ≤ 16 ^ 3 * (1 / 128 * (n : ℝ)) ^ 3 * cM m * (E * E) := by
          gcongr
      _ = _ := by rw [hV]; ring
  have i1 : IntegrableOn (fun y ↦ F y ^ 2) (bx (1 / 128 * n)) :=
    have hFc1 : Continuous fun y ↦ F y ^ 2 := hFc.pow 2
    integrableOn_bx (B := b ^ 2) hFc1 (by positivity) fun y ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hF0 y) (hFb y) 2
  have hFc2 : Continuous fun y ↦ F y ^ (γ / 2) :=
    hFc.rpow_const fun _ ↦ Or.inr (by linarith)
  have i2 : IntegrableOn (fun y ↦ F y ^ (γ / 2)) (bx (1 / 128 * n)) :=
    integrableOn_bx (B := b ^ (γ / 2)) hFc2 (by positivity) fun y ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hF0 y) _)]
      exact Real.rpow_le_rpow (hF0 y) (hFb y) (by linarith)
  have hfin : volume (bx (1 / 128 * n)) ≠ ⊤ := by
    rw [volume_bx (by positivity)]; exact ENNReal.ofReal_ne_top
  have hVr : (volume : Measure (ℂ × ℝ)).real (bx (1 / 128 * n)) = V := by
    rw [Measure.real, volume_bx (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have i3 : IntegrableOn (fun _ : ℂ × ℝ ↦ E ^ (γ / 2)) (bx (1 / 128 * n)) :=
    integrableOn_const hfin
  have i4 : IntegrableOn (fun y ↦ E ^ (γ / 2 - 2) * F y ^ 2 + E ^ (γ / 2)) (bx (1 / 128 * n)) :=
    (i1.const_mul _).add i3
  have h5 : ∫ y in bx (1 / 128 * n), F y ^ (γ / 2) ≤ V * ((512 * cM m + 1) * E ^ (γ / 2)) := by
    calc _ ≤ ∫ y in bx (1 / 128 * n), (E ^ (γ / 2 - 2) * F y ^ 2 + E ^ (γ / 2)) :=
          setIntegral_mono i2 i4 fun y ↦
            rpow_le_sq (by linarith) (by linarith) (hF0 y) hne
      _ = E ^ (γ / 2 - 2) * (∫ y in bx (1 / 128 * n), F y ^ 2) + V * E ^ (γ / 2) := by
          rw [integral_add (i1.const_mul _) i3, integral_const_mul, setIntegral_const, hVr,
            smul_eq_mul]
      _ ≤ E ^ (γ / 2 - 2) * (512 * V * cM m * E ^ 2) + V * E ^ (γ / 2) := by gcongr
      _ = 512 * V * cM m * (E ^ (γ / 2 - 2) * E ^ 2) + V * E ^ (γ / 2) := by ring
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hne,
            show γ / 2 - 2 + ((2 : ℕ) : ℝ) = γ / 2 by push_cast; ring]
          ring
  have hcard : (s.card : ℝ) ≤ 387 * n := by
    have := card_strip_le hA hn hs hu (by norm_num : (0 : ℝ) ≤ 64) (D := 2 * n) (by positivity)
      hstr fun i hi j hj ↦ by
        rw [mul_div_assoc, div_self hn'.ne', mul_one]
        exact (norm_sub_le _ _).trans (by linarith [gc_norm hn (hs hi), gc_norm hn (hs hj)])
    refine this.trans ?_
    nlinarith
  have hT0 : 0 ≤ ∑ i ∈ s, ‖a i‖ ^ γ := Finset.sum_nonneg fun i _ ↦ by positivity
  have h6 : E ^ (γ / 2) ≤ 387 * (n : ℝ) ^ (γ / 2 - 1) * ∑ i ∈ s, ‖a i‖ ^ γ := by
    have h7 := Real.rpow_sum_le_const_mul_sum_rpow s (fun i ↦ ‖a i‖ ^ 2)
      (by linarith : (1 : ℝ) ≤ γ / 2)
    have h8 (i : ℤ × ℤ) : |‖a i‖ ^ 2| ^ (γ / 2) = ‖a i‖ ^ γ := by
      rw [abs_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      push_cast; ring
    simp only [h8] at h7
    have h9 : ∑ i ∈ s, |‖a i‖ ^ 2| = E :=
      Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (by positivity)
    rw [h9] at h7
    refine h7.trans ?_
    gcongr
    calc (s.card : ℝ) ^ (γ / 2 - 1) ≤ (387 * n) ^ (γ / 2 - 1) :=
          Real.rpow_le_rpow (by positivity) hcard (by linarith)
      _ = 387 ^ (γ / 2 - 1) * (n : ℝ) ^ (γ / 2 - 1) := Real.mul_rpow (by norm_num) hn'.le
      _ ≤ 387 ^ (1 : ℝ) * (n : ℝ) ^ (γ / 2 - 1) := by
          gcongr <;> linarith
      _ = _ := by rw [Real.rpow_one]
  calc _ ≤ _ := h5
    _ ≤ V * ((512 * cM m + 1) * (387 * (n : ℝ) ^ (γ / 2 - 1) * ∑ i ∈ s, ‖a i‖ ^ γ)) := by gcongr
    _ = _ := by ring

open scoped Classical in
/-- The transversal triples of cells. -/
private def TrS (p : ℂ → ℂ) (n : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
  (Gd n ×ˢ Gd n ×ˢ Gd n).filter fun q ↦ Tr p n q.1 q.2.1 q.2.2

/-- The fine cells of a family inside one coarse cell. -/
private def cl (k : ℕ) (s : Finset (ℤ × ℤ)) (J : ℤ × ℤ) : Finset (ℤ × ℤ) :=
    s.filter fun i ↦ pr k i = J

/-- The constant of the planar part for coarse cells of side `1 / m`. -/
private def cK (m : ℕ) : ℝ := 16 * (160000 * (m : ℝ) ^ 2 +
  ((m : ℝ) ^ 2) ^ 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ 2 * ((512 * cM m + 1) * 387)) + 1)

private theorem cK_pos (m : ℕ) : 0 < cK m := by
  have := cM_nonneg (Nat.cast_nonneg (α := ℝ) m); unfold cK; positivity

/-- The averaged two-scale broad-narrow inequality for exponential sums. -/
private theorem integral_Sm_le {γ : ℝ} (hγ : 2 ≤ γ) (hγ4 : γ ≤ 4) {φ : ℂ → ℝ} {p : ℂ → ℂ}
    {P : ℂ → ℂ →L[ℝ] ℂ} (hA : Adm φ p P) {m k n : ℕ} (hm : 0 < m) (hk : 0 < k) (hmk : n = m * k)
    (a : ℤ × ℤ → ℂ) :
    ∫ y in bx (1 / 128 * n), ‖Sm φ n (Gd n) a y‖ ^ γ ≤
      2560000 * (∑ J ∈ Gd m, ∫ y in bx (1 / 128 * n), ‖Sm φ n (cl k (Gd n) J) a y‖ ^ γ) +
      8 * (1 / 128 * n) ^ 3 * (cK m * (n : ℝ) ^ (γ / 2 - 1) * (∑ i ∈ Gd n, ‖a i‖ ^ γ) +
        (n : ℝ) ^ (4 * γ) * ∑ q ∈ TrS p n, (‖a q.1‖ * ‖a q.2.1‖ * ‖a q.2.2‖) ^ (γ / 3)) := by
  classical
  have hγ0 : 0 < γ := by linarith
  have hn : 0 < n := hmk ▸ Nat.mul_pos hm hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set V : ℝ := 8 * (1 / 128 * n) ^ 3 with hV
  have hV0 : 0 ≤ V := by positivity
  set T := ∑ i ∈ Gd n, ‖a i‖ ^ γ with hT
  set B := ∑ q ∈ TrS p n, (‖a q.1‖ * ‖a q.2.1‖ * ‖a q.2.2‖) ^ (γ / 3) with hB
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ by positivity
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun q _ ↦ by positivity
  have hcK := cK_pos m
  have hcM := cM_nonneg hm'.le
  have hVr : (volume : Measure (ℂ × ℝ)).real (bx (1 / 128 * n)) = V := by
    rw [Measure.real, volume_bx (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hfin : volume (bx (1 / 128 * n)) ≠ ⊤ := by
    rw [volume_bx (by positivity)]; exact ENNReal.ofReal_ne_top
  have hint (s : Finset (ℤ × ℤ)) :
      IntegrableOn (fun y ↦ ‖Sm φ n s a y‖ ^ γ) (bx (1 / 128 * n)) :=
    integrableOn_bx (B := (∑ i ∈ s, ‖a i‖) ^ γ)
      ((continuous_Sm φ n s a).norm.rpow_const fun _ ↦ Or.inr hγ0.le) (by positivity)
      fun y ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (norm_nonneg _) (norm_Sm_le φ n s a y) hγ0.le
  set I : ℤ × ℤ → ℝ := fun J ↦ ∫ y in bx (1 / 128 * n), ‖Sm φ n (cl k (Gd n) J) a y‖ ^ γ with hI
  have hI0 (J : ℤ × ℤ) : 0 ≤ I J := integral_nonneg fun y ↦ by positivity
  have hIs : 0 ≤ ∑ J ∈ Gd m, I J := Finset.sum_nonneg fun J _ ↦ hI0 J
  have hconst {c : ℝ} (hc : ∀ y, ‖Sm φ n (Gd n) a y‖ ^ γ ≤ c) :
      ∫ y in bx (1 / 128 * n), ‖Sm φ n (Gd n) a y‖ ^ γ ≤ V * c := by
    calc _ ≤ ∫ _y in bx (1 / 128 * n), c := setIntegral_mono (hint _) (integrableOn_const hfin) hc
      _ = V * c := by rw [setIntegral_const, hVr, smul_eq_mul]
  have hGne : (Gd n).Nonempty := ⟨(0, 0), by simp [Gd, hn]⟩
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (Gd n) (fun i ↦ ‖a i‖) hGne
  set A := ‖a i0‖ with hAd
  have hAT : A ^ γ ≤ T := Finset.single_le_sum
    (f := fun i ↦ ‖a i‖ ^ γ) (fun i _ ↦ by positivity) hi0
  have hSA (y : ℂ × ℝ) : ‖Sm φ n (Gd n) a y‖ ≤ n ^ 2 * A := by
    refine (norm_Sm_le φ n _ a y).trans ((Finset.sum_le_sum hmax).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul, card_Gd]
  rcases (norm_nonneg (a i0)).eq_or_lt with hA0 | hApos
  · have h0 : A = 0 := hA0.symm
    refine (hconst (c := 0) fun y ↦ ?_).trans (by rw [mul_zero]; positivity)
    have h1 : ‖Sm φ n (Gd n) a y‖ = 0 :=
      le_antisymm (by have := hSA y; rwa [h0, mul_zero] at this) (norm_nonneg _)
    rw [h1, Real.zero_rpow hγ0.ne']
  set s := (Gd n).filter fun i ↦ A ≤ n ^ 2 * ‖a i‖ with hs
  have hsG : s ⊆ Gd n := Finset.filter_subset _ _
  rcases strip_or_triple p hn s with ⟨i, hi, j, hj, l, hl, hTr⟩ | ⟨u, hu, hstr⟩
  · -- a transversal triple dominates everything
    have h1 : (‖a i‖ * ‖a j‖ * ‖a l‖) ^ (γ / 3) ≤ B := by
      refine Finset.single_le_sum (s := TrS p n) (a := (i, j, l))
        (f := fun q ↦ (‖a q.1‖ * ‖a q.2.1‖ * ‖a q.2.2‖) ^ (γ / 3))
        (fun q _ ↦ by positivity) ?_
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hsG hi,
        Finset.mem_product.2 ⟨hsG hj, hsG hl⟩⟩, hTr⟩
    have h2 : A ^ 3 ≤ (n : ℝ) ^ 6 * (‖a i‖ * ‖a j‖ * ‖a l‖) := by
      have q1 := (Finset.mem_filter.1 hi).2
      have q2 := (Finset.mem_filter.1 hj).2
      have q3 := (Finset.mem_filter.1 hl).2
      calc A ^ 3 = A * A * A := by ring
        _ ≤ (n ^ 2 * ‖a i‖) * (n ^ 2 * ‖a j‖) * (n ^ 2 * ‖a l‖) := by gcongr
        _ = _ := by ring
    have h3 : (n ^ 2 * A) ^ γ ≤ (n : ℝ) ^ (4 * γ) * B := by
      calc (n ^ 2 * A) ^ γ = (n : ℝ) ^ (2 * γ) * (A ^ 3) ^ (γ / 3) := by
            rw [Real.mul_rpow (by positivity) hApos.le, ← Real.rpow_natCast, ← Real.rpow_natCast,
              ← Real.rpow_mul hn'.le, ← Real.rpow_mul hApos.le]
            congr 2
            push_cast; ring
        _ ≤ (n : ℝ) ^ (2 * γ) * ((n : ℝ) ^ 6 * (‖a i‖ * ‖a j‖ * ‖a l‖)) ^ (γ / 3) := by
            gcongr
        _ = (n : ℝ) ^ (4 * γ) * (‖a i‖ * ‖a j‖ * ‖a l‖) ^ (γ / 3) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc, ← Real.rpow_natCast,
              ← Real.rpow_mul hn'.le, ← Real.rpow_add hn']
            congr 2
            push_cast; ring
        _ ≤ _ := by gcongr
    refine (hconst (c := (n : ℝ) ^ (4 * γ) * B) fun y ↦ ?_).trans ?_
    · exact (Real.rpow_le_rpow (norm_nonneg _) (hSA y) hγ0.le).trans h3
    · have h4 : 0 ≤ cK m * (n : ℝ) ^ (γ / 2 - 1) * T := by positivity
      have h5 : V * ((n : ℝ) ^ (4 * γ) * B) ≤
          V * (cK m * (n : ℝ) ^ (γ / 2 - 1) * T + (n : ℝ) ^ (4 * γ) * B) := by gcongr; linarith
      linarith
  · -- the significant cells lie in a strip
    have hne : 0 < ∑ i ∈ s, ‖a i‖ ^ 2 := by
      have h1 : i0 ∈ s := Finset.mem_filter.2 ⟨hi0, by
        have : (1 : ℝ) ≤ n ^ 2 := one_le_pow₀ hn1
        nlinarith⟩
      exact lt_of_lt_of_le (by positivity : 0 < ‖a i0‖ ^ 2)
        (Finset.single_le_sum (f := fun i ↦ ‖a i‖ ^ 2) (fun i _ ↦ by positivity) h1)
    -- the insignificant cells contribute at most the largest coefficient
    have hins (t : Finset (ℤ × ℤ)) (ht : t ⊆ Gd n) (y : ℂ × ℝ) :
        ‖Sm φ n t a y - Sm φ n (t.filter fun i ↦ A ≤ n ^ 2 * ‖a i‖) a y‖ ≤ A := by
      have h4 : Sm φ n t a y - Sm φ n (t.filter fun i ↦ A ≤ n ^ 2 * ‖a i‖) a y =
          Sm φ n (t.filter fun i ↦ ¬ A ≤ n ^ 2 * ‖a i‖) a y := by
        rw [sub_eq_iff_eq_add']
        exact (Finset.sum_filter_add_sum_filter_not t (fun i ↦ A ≤ n ^ 2 * ‖a i‖) _).symm
      rw [h4]
      refine (norm_Sm_le φ n _ a y).trans ?_
      calc _ ≤ ∑ _i ∈ t.filter (fun i ↦ ¬ A ≤ n ^ 2 * ‖a i‖), A / n ^ 2 := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have := (Finset.mem_filter.1 hi).2
            rw [le_div_iff₀ (by positivity)]
            linarith [not_le.1 this]
        _ ≤ ∑ _i ∈ Gd n, A / n ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans ht)
              fun _ _ _ ↦ by positivity
        _ = A := by
            rw [Finset.sum_const, nsmul_eq_mul, card_Gd]; field_simp
    have hins1 (y : ℂ × ℝ) : ‖Sm φ n (Gd n) a y‖ ^ γ ≤ 16 * (‖Sm φ n s a y‖ ^ γ + A ^ γ) := by
      refine (Real.rpow_le_rpow (norm_nonneg _) ?_ hγ0.le).trans
        (add_rpow_le hγ0.le hγ4 (norm_nonneg _) hApos.le)
      have h1 := hins (Gd n) subset_rfl y
      have h2 := norm_sub_norm_le (Sm φ n (Gd n) a y) (Sm φ n s a y)
      linarith
    have hins2 (J : ℤ × ℤ) (y : ℂ × ℝ) : ‖Sm φ n (cl k s J) a y‖ ^ γ ≤
        16 * (‖Sm φ n (cl k (Gd n) J) a y‖ ^ γ + A ^ γ) := by
      refine (Real.rpow_le_rpow (norm_nonneg _) ?_ hγ0.le).trans
        (add_rpow_le hγ0.le hγ4 (norm_nonneg _) hApos.le)
      have h1 := hins (cl k (Gd n) J) (Finset.filter_subset _ _) y
      have h2 : (cl k (Gd n) J).filter (fun i ↦ A ≤ n ^ 2 * ‖a i‖) = cl k s J := by
        rw [cl, cl, hs, Finset.filter_filter, Finset.filter_filter]
        exact Finset.filter_congr fun i _ ↦ and_comm
      rw [h2, norm_sub_rev] at h1
      have h3 := norm_sub_norm_le (Sm φ n (cl k s J) a y) (Sm φ n (cl k (Gd n) J) a y)
      linarith
    set N : ℝ := (m : ℝ) ^ 2 with hN
    have hN1 : 1 ≤ N := one_le_pow₀ hm1
    set Fr := (Gd m ×ˢ Gd m).filter (fun q ↦ ¬ Nr q.1 q.2) with hFr
    set D : (ℤ × ℤ) × (ℤ × ℤ) → ℂ × ℝ → ℝ := fun q y ↦
      (‖Sm φ n (cl k s q.1) a y‖ * ‖Sm φ n (cl k s q.2) a y‖) ^ (γ / 2) with hD
    have hfib (y : ℂ × ℝ) : Sm φ n s a y = ∑ J ∈ Gd m, Sm φ n (cl k s J) a y :=
      (Finset.sum_fiberwise_of_maps_to (g := pr k) (t := Gd m)
        (fun i hi ↦ pr_mem hk (hmk ▸ hsG hi)) _).symm
    have hdich (y : ℂ × ℝ) : ‖Sm φ n s a y‖ ^ γ ≤
        10 ^ 4 * (∑ J ∈ Gd m, ‖Sm φ n (cl k s J) a y‖ ^ γ) + N ^ 6 * ∑ q ∈ Fr, D q y := by
      rw [hfib]
      exact sum_dichotomy hγ0 hγ4 hN1 (card_Gd m).le _
    have hDi (q : (ℤ × ℤ) × (ℤ × ℤ)) : IntegrableOn (D q) (bx (1 / 128 * n)) := by
      have h0 : Continuous fun y ↦ ‖Sm φ n (cl k s q.1) a y‖ * ‖Sm φ n (cl k s q.2) a y‖ :=
        (continuous_Sm φ n _ a).norm.mul (continuous_Sm φ n _ a).norm
      have h1 : Continuous (D q) := h0.rpow_const fun _ ↦ Or.inr (by linarith)
      refine integrableOn_bx (B := ((∑ i ∈ cl k s q.1, ‖a i‖) *
        ∑ i ∈ cl k s q.2, ‖a i‖) ^ (γ / 2)) h1 (by positivity) fun y ↦ ?_
      simp only [hD]
      rw [Real.norm_of_nonneg (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      have := norm_Sm_le φ n (cl k s q.1) a y
      have := norm_Sm_le φ n (cl k s q.2) a y
      gcongr
    set K₁ : ℝ := (512 * cM m + 1) * 387 with hK₁
    have hK₁0 : 0 ≤ K₁ := by positivity
    have hnγ : 1 ≤ (n : ℝ) ^ (γ / 2 - 1) := Real.one_le_rpow hn1 (by linarith)
    have hTs : ∑ i ∈ s, ‖a i‖ ^ γ ≤ T :=
      Finset.sum_le_sum_of_subset_of_nonneg hsG fun i _ _ ↦ by positivity
    have hDb : ∀ q ∈ Fr, ∫ y in bx (1 / 128 * n), D q y ≤
        V * (K₁ * (n : ℝ) ^ (γ / 2 - 1) * T) := by
      intro q hq
      refine (integral_pair_le hγ hγ4 hA hn hsG (s₁ := cl k s q.1) (s₂ := cl k s q.2)
        (Finset.filter_subset _ _) (Finset.filter_subset _ _) hu hm' hstr
        (fun i hi j hj ↦ ?_) a hne).trans (by rw [← hK₁]; gcongr)
      have h1 := (Finset.mem_filter.1 hq).2
      rw [← (Finset.mem_filter.1 hi).2, ← (Finset.mem_filter.1 hj).2] at h1
      subst hmk
      exact sep_of_not_Nr hm hk h1
    have hFrc : (Fr.card : ℝ) ≤ N * N := by
      have h1 : Fr.card ≤ (Gd m).card * (Gd m).card :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_product _ _).le
      have h2 : (Fr.card : ℝ) ≤ (Gd m).card * (Gd m).card := by exact_mod_cast h1
      rwa [card_Gd] at h2
    have hpt (y : ℂ × ℝ) : ‖Sm φ n (Gd n) a y‖ ^ γ ≤
        2560000 * (∑ J ∈ Gd m, (‖Sm φ n (cl k (Gd n) J) a y‖ ^ γ + A ^ γ)) +
          (16 * N ^ 6 * (∑ q ∈ Fr, D q y) + 16 * A ^ γ) := by
      have h1 : ∑ J ∈ Gd m, ‖Sm φ n (cl k s J) a y‖ ^ γ ≤
          16 * ∑ J ∈ Gd m, (‖Sm φ n (cl k (Gd n) J) a y‖ ^ γ + A ^ γ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun J _ ↦ hins2 J y
      have h2 := hins1 y
      have h3 := hdich y
      linarith
    have iA : IntegrableOn (fun _ : ℂ × ℝ ↦ A ^ γ) (bx (1 / 128 * n)) := integrableOn_const hfin
    have iJ (J : ℤ × ℤ) : IntegrableOn (fun y ↦ ‖Sm φ n (cl k (Gd n) J) a y‖ ^ γ + A ^ γ)
        (bx (1 / 128 * n)) := (hint _).add iA
    have i1 : IntegrableOn (fun y ↦ 2560000 *
        (∑ J ∈ Gd m, (‖Sm φ n (cl k (Gd n) J) a y‖ ^ γ + A ^ γ))) (bx (1 / 128 * n)) :=
      (integrable_finsetSum _ fun J _ ↦ iJ J).const_mul _
    have i2 : IntegrableOn (fun y ↦ 16 * N ^ 6 * (∑ q ∈ Fr, D q y)) (bx (1 / 128 * n)) :=
      (integrable_finsetSum _ fun q _ ↦ hDi q).const_mul _
    have i3 : IntegrableOn (fun _ : ℂ × ℝ ↦ 16 * A ^ γ) (bx (1 / 128 * n)) :=
      integrableOn_const hfin
    have i4 : IntegrableOn (fun y ↦ 16 * N ^ 6 * (∑ q ∈ Fr, D q y) + 16 * A ^ γ)
        (bx (1 / 128 * n)) := i2.add i3
    calc _ ≤ ∫ y in bx (1 / 128 * n), (2560000 *
          (∑ J ∈ Gd m, (‖Sm φ n (cl k (Gd n) J) a y‖ ^ γ + A ^ γ)) +
          (16 * N ^ 6 * (∑ q ∈ Fr, D q y) + 16 * A ^ γ)) :=
          setIntegral_mono (hint _) (i1.add i4) hpt
      _ = 2560000 * (∑ J ∈ Gd m, (I J + V * A ^ γ)) +
          (16 * N ^ 6 * (∑ q ∈ Fr, ∫ y in bx (1 / 128 * n), D q y) + V * (16 * A ^ γ)) := by
          rw [integral_add i1 i4, integral_add i2 i3, integral_const_mul,
            integral_const_mul, integral_finsetSum _ fun J _ ↦ iJ J,
            integral_finsetSum _ fun q _ ↦ hDi q, setIntegral_const, hVr, smul_eq_mul]
          congr 2
          exact Finset.sum_congr rfl fun J _ ↦ by
            rw [integral_add (hint _) iA, setIntegral_const, hVr, smul_eq_mul]
      _ ≤ 2560000 * ((∑ J ∈ Gd m, I J) + N * (V * ((n : ℝ) ^ (γ / 2 - 1) * T))) +
          (16 * N ^ 6 * (N * N * (V * (K₁ * (n : ℝ) ^ (γ / 2 - 1) * T))) +
            V * (16 * ((n : ℝ) ^ (γ / 2 - 1) * T))) := by
          have hAT' : A ^ γ ≤ (n : ℝ) ^ (γ / 2 - 1) * T :=
            hAT.trans (le_mul_of_one_le_left hT0 hnγ)
          gcongr
          · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_Gd]
            gcongr
          · refine (Finset.sum_le_sum hDb).trans ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            gcongr
      _ = 2560000 * (∑ J ∈ Gd m, I J) + V * (cK m * (n : ℝ) ^ (γ / 2 - 1) * T) := by
          rw [cK, ← hN, ← hK₁]; ring
      _ ≤ _ := by
          gcongr
          have : 0 ≤ (n : ℝ) ^ (4 * γ) * B := by positivity
          linarith

/-- The restriction of a density to one cell. -/
private def ct (n : ℕ) (i : ℤ × ℤ) (f : ℂ → ℂ) : ℂ → ℂ := (ix n ⁻¹' {i}).indicator f

private theorem Un.ct {f : ℂ → ℂ} (h : Un f) (n : ℕ) (i : ℤ × ℤ) : Un (ct n i f) := by
  have hm : MeasurableSet (ix n ⁻¹' {i}) := measurable_ix n (measurableSet_singleton i)
  refine ⟨h.meas.indicator hm, fun ξ ↦ (norm_indicator_le_norm_self _ _).trans (h.le ξ), fun ξ hξ ↦
    ?_⟩
  by_cases h1 : ξ ∈ ix n ⁻¹' {i}
  · rw [MathlibExt.Analysis.SphereRestrictionExponentWanted.ct, indicator_of_mem h1, h.supp ξ hξ]
  · exact indicator_of_notMem h1 _

private theorem ct_ne {n : ℕ} {i : ℤ × ℤ} {f : ℂ → ℂ} {ξ : ℂ} (h : ct n i f ξ ≠ 0) :
    ix n ξ = i ∧ f ξ ≠ 0 := by
  have h1 : ξ ∈ ix n ⁻¹' {i} := by
    by_contra h2; exact h (indicator_of_notMem h2 _)
  refine ⟨h1, ?_⟩
  rwa [ct, indicator_of_mem h1] at h

/-- Weighted sums over the cells reassemble a density. -/
private theorem sum_ct {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ} (h : Un f) (b : ℤ × ℤ → ℂ) (ξ : ℂ) :
    ∑ i ∈ Gd n, b i * ct n i f ξ = b (ix n ξ) * f ξ := by
  by_cases hξ : ξ ∈ Q0
  · rw [Finset.sum_eq_single (ix n ξ)]
    · rw [ct, indicator_of_mem (by simp)]
    · intro i _ hi
      rw [ct, indicator_of_notMem (by simpa using hi.symm), mul_zero]
    · exact fun h1 ↦ absurd (ix_mem hn hξ) h1
  · rw [h.supp ξ hξ, mul_zero]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [(h.ct n i).supp ξ hξ, mul_zero]

private theorem Un.int {f : ℂ → ℂ} (h : Un f) : Integrable f := h.cp.integrable

private theorem Ex_int {φ : ℂ → ℝ} (hφ : Continuous φ) {f : ℂ → ℂ} (h : Un f) (y : ℂ × ℝ) :
    Integrable fun ξ ↦ ch (y.2 * φ ξ + ⟪y.1, ξ⟫) * f ξ := by
  have hg : Measurable fun ξ ↦ y.2 * φ ξ + ⟪y.1, ξ⟫ :=
    (hφ.measurable.const_mul _).add (Continuous.measurable (by fun_prop))
  exact (h.ch_mul hg).int

/-- The sum of the cell pieces. -/
private theorem sum_Ex_ct {φ : ℂ → ℝ} (hφ : Continuous φ) {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ}
    (h : Un f)
    (b : ℤ × ℤ → ℂ) (x : ℂ × ℝ) :
    ∑ i ∈ Gd n, Ex φ (ct n i f) x * b i = Ex φ (fun ξ ↦ b (ix n ξ) * f ξ) x := by
  simp only [Ex_eq]
  have h1 (i : ℤ × ℤ) : Integrable fun ξ ↦ ch (x.2 * φ ξ + ⟪x.1, ξ⟫) * ct n i f ξ * b i :=
    (Ex_int hφ (h.ct n i) x).mul_const _
  calc _ = ∑ i ∈ Gd n, ∫ ξ, ch (x.2 * φ ξ + ⟪x.1, ξ⟫) * ct n i f ξ * b i :=
        Finset.sum_congr rfl fun i _ ↦ (integral_mul_const _ _).symm
    _ = ∫ ξ, ∑ i ∈ Gd n, ch (x.2 * φ ξ + ⟪x.1, ξ⟫) * ct n i f ξ * b i :=
        (integral_finsetSum _ fun i _ ↦ h1 i).symm
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        simp only
        rw [← sum_ct hn h b ξ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem norm_ch_sub_one_le (h : ℝ) : ‖ch h - 1‖ ≤ 7 * |h| := by
  rw [ch_eq, mul_comm]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos]
  have := Real.pi_lt_d2
  have := abs_nonneg h
  nlinarith

/-- The error in replacing the phase by its value at the centre of the cell. -/
private theorem exists_err {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ} (hA : Adm φ p P) {n : ℕ}
    (hn : 2 ≤ n) {f : ℂ → ℂ} (h : Un f) {y : ℂ × ℝ} (hy : y ∈ bx (1 / 128 * n)) :
    ∃ g : ℂ → ℂ, Un g ∧ ∀ x, Ex φ f (x + y) =
      Sm φ n (Gd n) (fun i ↦ Ex φ (ct n i f) x) y + 4⁻¹ * Ex φ g x := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set b : ℤ × ℤ → ℂ := fun i ↦ ch (y.2 * (fq φ n i).2 + ⟪y.1, (fq φ n i).1⟫) with hb
  have hbm : Measurable fun ξ ↦ b (ix n ξ) := (measurable_of_countable b).comp (measurable_ix n)
  have hem : Measurable fun ξ ↦ ch (y.2 * φ ξ + ⟪y.1, ξ⟫) :=
    continuous_ch.measurable.comp ((hA.cont.measurable.const_mul _).add
      (Continuous.measurable (by fun_prop)))
  have hsmall (ξ : ℂ) (hξ : ξ ∈ Q0) : ‖ch (y.2 * φ ξ + ⟪y.1, ξ⟫) - b (ix n ξ)‖ ≤ 4⁻¹ := by
    set c := gc n (ix n ξ) with hc
    have e1 : ch (y.2 * φ ξ + ⟪y.1, ξ⟫) - b (ix n ξ) =
        b (ix n ξ) * (ch (y.2 * (φ ξ - φ c) + ⟪y.1, ξ - c⟫) - 1) := by
      rw [mul_sub, mul_one, hb]
      simp only [fq]
      rw [← ch_add]
      congr 2
      rw [inner_sub_right]
      ring
    have hd := norm_sub_gc_le hn0 ξ
    rw [← hc] at hd
    have hc1 : ‖c‖ ≤ 1 := gc_norm hn0 (ix_mem hn0 hξ)
    have hinv : (1 : ℝ) / n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    have e2 := hA.abs_phi_sub_le (a := c) (b := ξ)
      (K := 3 / 2) (by linarith) (by norm_num)
    obtain ⟨y1, y2, y3⟩ := hy
    have e3 : |⟪y.1, ξ - c⟫| ≤ 2 * (1 / 128 * n) * ‖ξ - c‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      gcongr
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
    have e4 : |y.2 * (φ ξ - φ c)| ≤ (1 / 128 * n) * (101 / 100 * (3 / 2) * ‖ξ - c‖) := by
      rw [abs_mul]; gcongr
    have e5 : n * ‖ξ - c‖ ≤ 1 := by rw [le_div_iff₀ hn'] at hd; linarith
    rw [e1, norm_mul, hb]
    simp only [norm_ch, one_mul]
    refine (norm_ch_sub_one_le _).trans ?_
    have e6 := abs_add_le (y.2 * (φ ξ - φ c)) ⟪y.1, ξ - c⟫
    have e7 : (1 / 128 * n) * (101 / 100 * (3 / 2) * ‖ξ - c‖) =
      303 / 25600 * (n * ‖ξ - c‖) := by ring
    have e8 : 2 * (1 / 128 * n) * ‖ξ - c‖ = 1 / 64 * (n * ‖ξ - c‖) := by ring
    rw [e7] at e4
    rw [e8] at e3
    have e9 : (4⁻¹ : ℝ) = 1 / 4 := by norm_num
    rw [e9]
    linarith
  have hU : Un fun ξ ↦ 4 * ((ch (y.2 * φ ξ + ⟪y.1, ξ⟫) - b (ix n ξ)) * f ξ) := by
    refine ⟨((hem.sub hbm).mul h.meas).const_mul 4, fun ξ ↦ ?_,
      fun ξ hξ ↦ by rw [h.supp ξ hξ]; simp⟩
    by_cases hξ : ξ ∈ Q0
    · rw [norm_mul, norm_mul]
      have h1 := hsmall ξ hξ
      have h2 := h.le ξ
      have h8 : ‖(4 : ℂ)‖ = 4 := by simp
      rw [h8]
      calc _ ≤ (4 : ℝ) * (4⁻¹ * 1) := by gcongr
        _ = 1 := by norm_num
    · rw [h.supp ξ hξ]; simp
  refine ⟨_, hU, fun x ↦ ?_⟩
  · have h1 : Sm φ n (Gd n) (fun i ↦ Ex φ (ct n i f) x) y = Ex φ (fun ξ ↦ b (ix n ξ) * f ξ) x :=
      sum_Ex_ct hA.cont hn0 h b x
    rw [h1, Ex_eq, Ex_eq, Ex_eq, ← integral_const_mul, ← integral_add]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      simp only [Prod.snd_add, Prod.fst_add, inner_add_left]
      rw [show (x.2 + y.2) * φ ξ + (⟪x.1, ξ⟫ + ⟪y.1, ξ⟫) =
        (x.2 * φ ξ + ⟪x.1, ξ⟫) + (y.2 * φ ξ + ⟪y.1, ξ⟫) by ring, ch_add (x.2 * φ ξ + ⟪x.1, ξ⟫)]
      ring
    · have hU2 : Un fun ξ ↦ b (ix n ξ) * f ξ := ⟨hbm.mul h.meas, fun ξ ↦ by
        rw [norm_mul, hb]; simp only [norm_ch, one_mul]; exact h.le ξ, fun ξ hξ ↦ by
        rw [h.supp ξ hξ, mul_zero]⟩
      exact Ex_int hA.cont hU2 x
    · exact (Ex_int hA.cont hU x).const_mul _

/-- The broad part of the estimate. -/
private theorem exists_broad {γ : ℝ} (hγ : 10 / 3 ≤ γ) (n : ℕ) (hn : 2 ≤ n) : ∃ W : ℝ≥0∞, W ≠ ⊤ ∧
    ∀ {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ}, Adm φ p P → ∀ {f : ℂ → ℂ}, Un f → ∀ q ∈ TrS p n,
      ∀ X : ℝ,
      ∫⁻ x in slab X, (‖Ex φ (ct n q.1 f) x‖ₑ * ‖Ex φ (ct n q.2.1 f) x‖ₑ *
        ‖Ex φ (ct n q.2.2 f) x‖ₑ) ^ (γ / 3) ≤ W := by
  classical
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨l, hl2, C, hC0, hC⟩ := exists_tri_global (q := γ / 3) (θ := 1 / n ^ 2) (by linarith)
    (by positivity)
    (by rw [div_le_one (by positivity)]; nlinarith)
  obtain ⟨m, hm⟩ := exists_nat_ge (max l (2 * n))
  have hml : l ≤ m := (le_max_left _ _).trans hm
  have hmn : 2 * (n : ℝ) ≤ m := (le_max_right _ _).trans hm
  have hm' : (0 : ℝ) < m := by linarith
  have hm0 : 0 < m := by exact_mod_cast hm'
  set G3 := Gd m ×ˢ Gd m ×ˢ Gd m with hG3
  refine ⟨(G3.card : ℝ≥0∞) ^ (γ / 3 - 1) * (G3.card * ENNReal.ofReal C),
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
      (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top), ?_⟩
  intro φ p P hA f hf q hq X
  have hTr : Tr p n q.1 q.2.1 q.2.2 := (Finset.mem_filter.1 hq).2
  have hq1 := Finset.mem_product.1 (Finset.mem_filter.1 hq).1
  have hq2 := Finset.mem_product.1 hq1.2
  have hcp (i j : ℤ × ℤ) (hj : j ∈ Gd m) : Cp (ct m j (ct n i f)) (gc m j) l := by
    have hU := (hf.ct n i).ct m j
    refine ⟨⟨hU.meas, 1, hU.le⟩, (gc_norm hm0 hj).trans (by norm_num), hl2, fun ξ hξ ↦ ?_⟩
    by_contra hne
    have h1 := (ct_ne hne).1
    have h2 := ix_box hm0 ξ
    rw [h1] at h2
    have h3 : 1 / (2 * (m : ℝ)) ≤ 1 / l :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    exact hξ ⟨h2.1.trans h3, h2.2.trans h3⟩
  have hmeas {g : ℂ → ℂ} (hg : Un g) : Measurable fun x ↦ ‖Ex φ g x‖ₑ :=
    (measurable_Ex hA.cont hg.meas).eNorm
  have hsum (i : ℤ × ℤ) (x : ℂ × ℝ) : ‖Ex φ (ct n i f) x‖ₑ ≤
      ∑ j ∈ Gd m, ‖Ex φ (ct m j (ct n i f)) x‖ₑ := by
    have h1 := sum_Ex_ct hA.cont hm0 (hf.ct n i) (fun _ ↦ 1) x
    simp only [mul_one, one_mul] at h1
    rw [← h1]
    exact eNorm_sum_le _ _
  -- the centre of a small piece is near the centre of its cell
  have hnear (i j : ℤ × ℤ) (hi : i ∈ Gd n) (hj : j ∈ Gd m) (hne : ct m j (ct n i f) ≠ 0) :
      ‖p (gc m j) - p (gc n i)‖ ≤ 152 / 100 / n := by
    obtain ⟨ξ, hξ⟩ := Function.ne_iff.1 hne
    obtain ⟨h1, h2⟩ := ct_ne hξ
    obtain ⟨h3, -⟩ := ct_ne h2
    have h4 := norm_sub_gc_le hm0 ξ
    have h5 := norm_sub_gc_le hn0 ξ
    rw [h1] at h4
    rw [h3] at h5
    have h6 := hA.norm_p_sub_le' (a := gc n i) (b := gc m j)
      (by linarith [gc_norm hn0 hi]) (by linarith [gc_norm hm0 hj])
    have h7 := norm_sub_le_norm_sub_add_norm_sub (gc m j) ξ (gc n i)
    rw [norm_sub_rev (gc m j) ξ] at h7
    have h8 : (1 : ℝ) / m ≤ 1 / 2 * (1 / n) := by
      rw [div_mul_div_comm, one_mul]
      exact one_div_le_one_div_of_le (by positivity) hmn
    have h9 : 152 / 100 / (n : ℝ) = 152 / 100 * (1 / n) := by ring
    have h10 : (0 : ℝ) < 1 / n := by positivity
    rw [h9]; linarith
  have hone : ∀ r ∈ G3, ∫⁻ x in slab X, (‖Ex φ (ct m r.1 (ct n q.1 f)) x‖ₑ *
      ‖Ex φ (ct m r.2.1 (ct n q.2.1 f)) x‖ₑ * ‖Ex φ (ct m r.2.2 (ct n q.2.2 f)) x‖ₑ) ^ (γ / 3) ≤
        ENNReal.ofReal C := by
    intro r hr
    have hr1 := Finset.mem_product.1 hr
    have hr2 := Finset.mem_product.1 hr1.2
    have hz (x : ℂ × ℝ) : Ex φ 0 x = 0 := by rw [Ex_eq]; simp
    have h0γ : (0 : ℝ≥0∞) ^ (γ / 3) = 0 := ENNReal.zero_rpow_of_pos (by linarith)
    by_cases z1 : ct m r.1 (ct n q.1 f) = 0
    · simp [z1, hz, h0γ]
    by_cases z2 : ct m r.2.1 (ct n q.2.1 f) = 0
    · simp [z2, hz, h0γ]
    by_cases z3 : ct m r.2.2 (ct n q.2.2 f) = 0
    · simp [z3, hz, h0γ]
    have d1 := hnear _ _ hq1.1 hr1.1 z1
    have d2 := hnear _ _ hq2.1 hr2.1 z2
    have d3 := hnear _ _ hq2.2 hr2.2 z3
    have hpn (j : ℤ × ℤ) (hj : j ∈ Gd m) : ‖p (gc m j)‖ ≤ 2 := by
      have h1 := hA.norm_p_sub_le' (a := 0) (b := gc m j) (by simp)
        (by linarith [gc_norm hm0 hj])
      rw [hA.h0, sub_zero, sub_zero] at h1
      linarith [gc_norm hm0 hj]
    have h4 (i j : ℤ × ℤ) (hi : i ∈ Gd m) (hj : j ∈ Gd m) : ‖p (gc m i) - p (gc m j)‖ ≤ 4 :=
      (norm_sub_le _ _).trans (by linarith [hpn i hi, hpn j hj])
    obtain ⟨D, hD1, hv, hw, hdt⟩ := hTr
    have hdet : 1 / (n : ℝ) ^ 2 ≤ |dt (p (gc m r.2.1) - p (gc m r.1))
        (p (gc m r.2.2) - p (gc m r.1))| := by
      set v := p (gc n q.2.1) - p (gc n q.1) with hvd
      set w := p (gc n q.2.2) - p (gc n q.1) with hwd
      set α := (p (gc m r.2.1) - p (gc n q.2.1)) - (p (gc m r.1) - p (gc n q.1)) with hα
      set β := (p (gc m r.2.2) - p (gc n q.2.2)) - (p (gc m r.1) - p (gc n q.1)) with hβ
      have hα1 : ‖α‖ ≤ 4 / n := (norm_sub_le _ _).trans (by
        have : 4 / (n : ℝ) = 152 / 100 / n + 152 / 100 / n + 96 / 100 / n := by ring
        have h0 : 0 < 96 / 100 / (n : ℝ) := by positivity
        linarith)
      have hβ1 : ‖β‖ ≤ 4 / n := (norm_sub_le _ _).trans (by
        have : 4 / (n : ℝ) = 152 / 100 / n + 152 / 100 / n + 96 / 100 / n := by ring
        have h0 : 0 < 96 / 100 / (n : ℝ) := by positivity
        linarith)
      have e1 : dt (p (gc m r.2.1) - p (gc m r.1)) (p (gc m r.2.2) - p (gc m r.1)) =
          dt v w + (dt v β + dt α w + dt α β) := by
        rw [show p (gc m r.2.1) - p (gc m r.1) = v + α by rw [hvd, hα]; ring,
          show p (gc m r.2.2) - p (gc m r.1) = w + β by rw [hwd, hβ]; ring]
        simp only [dt, Complex.add_re, Complex.add_im]; ring
      have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD1
      have b1 : |dt v β| ≤ D * (4 / n) := (abs_dt_le _ _).trans (by gcongr)
      have b2 : |dt α w| ≤ 4 / n * D := (abs_dt_le _ _).trans (by gcongr)
      have b3 : |dt α β| ≤ 4 / n * (4 * D) := (abs_dt_le _ _).trans (by
        have : 4 / (n : ℝ) ≤ 4 * D := by
          have : 4 / (n : ℝ) = 4 * (1 / n) := by ring
          linarith
        have h2 := hβ1.trans this
        gcongr)
      have b4 := abs_add_le (dt v β + dt α w) (dt α β)
      have b5 := abs_add_le (dt v β) (dt α w)
      have b6 := abs_sub_abs_le_abs_sub (dt v w) (-(dt v β + dt α w + dt α β))
      rw [abs_neg, sub_neg_eq_add] at b6
      rw [e1]
      have b7 : 32 * D / n = 32 * (D * (1 / n)) := by ring
      have b8 : D * (4 / n) = 4 * (D * (1 / n)) := by ring
      have b9 : 4 / n * D = 4 * (D * (1 / n)) := by ring
      have b10 : 4 / n * (4 * D) = 16 * (D * (1 / n)) := by ring
      have b11 : 1 / (n : ℝ) ^ 2 ≤ D * (1 / n) := by
        calc 1 / (n : ℝ) ^ 2 = 1 / n * (1 / n) := by ring
          _ ≤ _ := by gcongr
      rw [b7] at hdt
      rw [b8] at b1
      rw [b9] at b2
      rw [b10] at b3
      have : 0 < D * (1 / n) := by positivity
      linarith
    have hU (i j : ℤ × ℤ) := ((hf.ct n i).ct m j).Nf_le
    have key := hC hA (hcp q.1 r.1 hr1.1) (hcp q.2.1 r.2.1 hr2.1) (hcp q.2.2 r.2.2 hr2.2)
      (hU _ _) (hU _ _) (hU _ _) (h4 _ _ hr2.1 hr1.1) (h4 _ _ hr2.2 hr1.1) (h4 _ _ hr2.2 hr2.1)
      hdet X
    refine le_trans (le_of_eq (lintegral_congr fun x ↦ ?_)) key
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity)
        (by linarith)]
  have hterm (r : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : Measurable fun x ↦
      (‖Ex φ (ct m r.1 (ct n q.1 f)) x‖ₑ * ‖Ex φ (ct m r.2.1 (ct n q.2.1 f)) x‖ₑ *
        ‖Ex φ (ct m r.2.2 (ct n q.2.2 f)) x‖ₑ) ^ (γ / 3) :=
    (((hmeas ((hf.ct n _).ct m _)).mul (hmeas ((hf.ct n _).ct m _))).mul
      (hmeas ((hf.ct n _).ct m _))).pow_const _
  calc _ ≤ ∫⁻ x in slab X, (G3.card : ℝ≥0∞) ^ (γ / 3 - 1) *
        ∑ r ∈ G3, (‖Ex φ (ct m r.1 (ct n q.1 f)) x‖ₑ * ‖Ex φ (ct m r.2.1 (ct n q.2.1 f)) x‖ₑ *
          ‖Ex φ (ct m r.2.2 (ct n q.2.2 f)) x‖ₑ) ^ (γ / 3) := by
        refine lintegral_mono fun x ↦ ?_
        refine le_trans (ENNReal.rpow_le_rpow ?_ (by linarith))
          (ENNReal.rpow_sum_le_const_mul_sum_rpow G3 _ (by linarith : (1 : ℝ) ≤ γ / 3))
        refine (mul_le_mul' (mul_le_mul' (hsum _ x) (hsum _ x)) (hsum _ x)).trans (le_of_eq ?_)
        rw [hG3, Finset.sum_product, mul_assoc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ (mul_assoc _ _ _).symm
    _ = (G3.card : ℝ≥0∞) ^ (γ / 3 - 1) * ∑ r ∈ G3, ∫⁻ x in slab X,
        (‖Ex φ (ct m r.1 (ct n q.1 f)) x‖ₑ * ‖Ex φ (ct m r.2.1 (ct n q.2.1 f)) x‖ₑ *
          ‖Ex φ (ct m r.2.2 (ct n q.2.2 f)) x‖ₑ) ^ (γ / 3) := by
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun r _ ↦ hterm r),
          lintegral_finsetSum _ fun r _ ↦ hterm r]
    _ ≤ (G3.card : ℝ≥0∞) ^ (γ / 3 - 1) * ∑ _r ∈ G3, ENNReal.ofReal C := by
        gcongr with r hr
        exact hone r hr
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem ofReal_split {c s v k t l b : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hv : 0 ≤ v) (hk : 0 ≤ k)
    (ht : 0 ≤ t) (hl : 0 ≤ l) (hb : 0 ≤ b) : ENNReal.ofReal (c * s + v * (k * t + l * b)) =
      ENNReal.ofReal c * ENNReal.ofReal s + ENNReal.ofReal v *
        (ENNReal.ofReal k * ENNReal.ofReal t + ENNReal.ofReal l * ENNReal.ofReal b) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hc,
    ENNReal.ofReal_mul hv, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hk, ENNReal.ofReal_mul hl]

/-- The averaged two-scale broad-narrow inequality, for lower integrals. -/
private theorem lintegral_Sm_le {γ : ℝ} (hγ : 2 ≤ γ) (hγ4 : γ ≤ 4) {φ : ℂ → ℝ} {p : ℂ → ℂ}
    {P : ℂ → ℂ →L[ℝ] ℂ} (hA : Adm φ p P) {m k n : ℕ} (hm : 0 < m) (hk : 0 < k) (hmk : n = m * k)
    (a : ℤ × ℤ → ℂ) :
    ∫⁻ y in bx (1 / 128 * n), ‖Sm φ n (Gd n) a y‖ₑ ^ γ ≤
      2560000 * (∑ J ∈ Gd m, ∫⁻ y in bx (1 / 128 * n), ‖Sm φ n (cl k (Gd n) J) a y‖ₑ ^ γ) +
      volume (bx (1 / 128 * n)) * (ENNReal.ofReal (cK m * (n : ℝ) ^ (γ / 2 - 1)) *
        (∑ i ∈ Gd n, ‖a i‖ₑ ^ γ) + ENNReal.ofReal ((n : ℝ) ^ (4 * γ)) *
          ∑ q ∈ TrS p n, (‖a q.1‖ₑ * ‖a q.2.1‖ₑ * ‖a q.2.2‖ₑ) ^ (γ / 3)) := by
  have hγ0 : 0 ≤ γ := by linarith
  have hcK := cK_pos m
  have h := integral_Sm_le hγ hγ4 hA hm hk hmk a
  have e1 (z : ℂ) : ‖z‖ₑ ^ γ = ENNReal.ofReal (‖z‖ ^ γ) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hγ0]
  have e2 (x y z : ℂ) : (‖x‖ₑ * ‖y‖ₑ * ‖z‖ₑ) ^ (γ / 3) =
      ENNReal.ofReal ((‖x‖ * ‖y‖ * ‖z‖) ^ (γ / 3)) := by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity)
        (by linarith)]
  have hint (s : Finset (ℤ × ℤ)) :
      IntegrableOn (fun y ↦ ‖Sm φ n s a y‖ ^ γ) (bx (1 / 128 * n)) :=
    integrableOn_bx (B := (∑ i ∈ s, ‖a i‖) ^ γ)
      ((continuous_Sm φ n s a).norm.rpow_const fun _ ↦ Or.inr hγ0) (by positivity)
      fun y ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (norm_nonneg _) (norm_Sm_le φ n s a y) hγ0
  have hL (s : Finset (ℤ × ℤ)) : ∫⁻ y in bx (1 / 128 * n), ‖Sm φ n s a y‖ₑ ^ γ =
      ENNReal.ofReal (∫ y in bx (1 / 128 * n), ‖Sm φ n s a y‖ ^ γ) := by
    simp only [e1]
    exact (ofReal_integral_eq_lintegral_ofReal (hint s)
      (Filter.Eventually.of_forall fun y ↦ by positivity)).symm
  have hI0 (J : ℤ × ℤ) : 0 ≤ ∫ y in bx (1 / 128 * n), ‖Sm φ n (cl k (Gd n) J) a y‖ ^ γ :=
    integral_nonneg fun y ↦ by positivity
  simp only [hL]
  simp only [e1, e2]
  refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
  rw [ofReal_split (by norm_num) (Finset.sum_nonneg fun J _ ↦ hI0 J) (by positivity) (by positivity)
    (Finset.sum_nonneg fun i _ ↦ by positivity) (by positivity)
    (Finset.sum_nonneg fun q _ ↦ by positivity), ENNReal.ofReal_sum_of_nonneg fun J _ ↦ hI0 J,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity,
    ENNReal.ofReal_sum_of_nonneg fun q _ ↦ by positivity, volume_bx (by positivity),
    ENNReal.ofReal_ofNat]

/-- Parabolic rescaling for the part of the extension coming from one coarse cell. -/
private theorem Eg_coarse_le {γ : ℝ} (hγ : 0 ≤ γ) {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ}
    (hA : Adm φ p P) {m k n : ℕ} (hm : 2 ≤ m) (hk : 0 < k) (hmk : n = m * k) {f : ℂ → ℂ}
    (hf : Un f) {J : ℤ × ℤ} (hJ : J ∈ Gd m) (y : ℂ × ℝ) {X : ℝ} (hX : 0 ≤ X) :
    ∫⁻ x in slab (2 * X), ‖Sm φ n (cl k (Gd n) J) (fun i ↦ Ex φ (ct n i f) x) y‖ₑ ^ γ ≤
      ENNReal.ofReal ((m : ℝ) ^ (4 - 2 * γ)) * Sg γ X := by
  classical
  have hm0 : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hn0 : 0 < n := hmk ▸ Nat.mul_pos hm0 hk
  set b : ℤ × ℤ → ℂ := fun i ↦
    if pr k i = J then ch (y.2 * (fq φ n i).2 + ⟪y.1, (fq φ n i).1⟫) else 0 with hb
  set g : ℂ → ℂ := fun ξ ↦ b (ix n ξ) * f ξ with hg
  have hb1 (i : ℤ × ℤ) : ‖b i‖ ≤ 1 := by
    simp only [hb]; split_ifs
    · rw [norm_ch]
    · simp
  have hbm : Measurable fun ξ ↦ b (ix n ξ) := (measurable_of_countable b).comp (measurable_ix n)
  have hE (x : ℂ × ℝ) : Sm φ n (cl k (Gd n) J) (fun i ↦ Ex φ (ct n i f) x) y = Ex φ g x := by
    rw [hg, ← sum_Ex_ct hA.cont hn0 hf b x, Sm, cl, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hb]; split_ifs <;> simp
  simp only [hE]
  have hgm : Measurable g := hbm.mul hf.meas
  have hg1 (ξ : ℂ) : ‖g ξ‖ ≤ 1 := by
    simp only [hg]
    rw [norm_mul]
    exact mul_le_one_real (hb1 _) (norm_nonneg _) (hf.le _)
  refine Eg_cell_le hγ hA (gc_norm hm0 hJ) (by exact_mod_cast hm) hgm hg1 (fun η hη ↦ ?_) hX
  by_contra hne
  have h1 : pr k (ix n (gc m J + ((m : ℝ)⁻¹ : ℝ) • η)) = J := by
    by_contra h; exact hne (by simp only [hg, hb, ite_eq_right h, zero_mul])
  rw [hmk, pr_ix hk] at h1
  have h2 := ix_bounds hm0 (gc m J + ((m : ℝ)⁻¹ : ℝ) • η)
  rw [h1] at h2
  apply hη
  have h3 (u v : ℝ) : m * (u + (m : ℝ)⁻¹ * v - u) = v := by field_simp; ring
  simpa only [Q0, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, h3] using h2

private theorem card_Gd_mul {n : ℕ} (hn : 0 < n) (r : ℝ) :
    ((Gd n).card : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ) ^ r) = ENNReal.ofReal ((n : ℝ) ^ (2 + r)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← ENNReal.ofReal_natCast, card_Gd, ← ENNReal.ofReal_mul (by positivity),
    Real.rpow_add hn', Real.rpow_ofNat]

/-- The average over shifts of the main term. -/
private theorem lintegral_main_le {γ : ℝ} (hγ : 2 ≤ γ) (hγ4 : γ ≤ 4) {φ : ℂ → ℝ} {p : ℂ → ℂ}
    {P : ℂ → ℂ →L[ℝ] ℂ} (hA : Adm φ p P) {m k n : ℕ} (hm : 2 ≤ m) (hk : 0 < k) (hmk : n = m * k)
    {f : ℂ → ℂ} (hf : Un f) {X : ℝ} (hX : 0 ≤ X) {Wb : ℝ≥0∞}
    (hW : ∀ q ∈ TrS p n, ∫⁻ x in slab (2 * X), (‖Ex φ (ct n q.1 f) x‖ₑ * ‖Ex φ (ct n q.2.1 f) x‖ₑ *
        ‖Ex φ (ct n q.2.2 f) x‖ₑ) ^ (γ / 3) ≤ Wb) :
    ∫⁻ y in bx (1 / 128 * n), ∫⁻ x in slab (2 * X),
        ‖Sm φ n (Gd n) (fun i ↦ Ex φ (ct n i f) x) y‖ₑ ^ γ ≤
      volume (bx (1 / 128 * n)) * ((ENNReal.ofReal (2560000 * (m : ℝ) ^ (6 - 2 * γ)) +
        ENNReal.ofReal (cK m * (n : ℝ) ^ (5 - 3 / 2 * γ))) * Sg γ X +
          ENNReal.ofReal ((n : ℝ) ^ (4 * γ)) *
            (((Gd n ×ˢ Gd n ×ˢ Gd n).card : ℝ≥0∞) * Wb)) := by
  classical
  have hγ0 : 0 ≤ γ := by linarith
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := hmk ▸ Nat.mul_pos hm0 hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn2 : (2 : ℝ) ≤ n := by
    have : 2 ≤ n := hmk ▸ hm.trans (Nat.le_mul_of_pos_right m hk)
    exact_mod_cast this
  have hcK := cK_pos m
  set B := bx (1 / 128 * n) with hB
  set V := volume B with hV
  have hVt : V ≠ ⊤ := by rw [hV, hB, volume_bx (by positivity)]; exact ENNReal.ofReal_ne_top
  have hmE {g : ℂ → ℂ} (hg : Un g) : Measurable (Ex φ g) := measurable_Ex hA.cont hg.meas
  set a : ℂ × ℝ → ℤ × ℤ → ℂ := fun x i ↦ Ex φ (ct n i f) x with ha
  have hjm (s : Finset (ℤ × ℤ)) : Measurable fun q : (ℂ × ℝ) × (ℂ × ℝ) ↦
      ‖Sm φ n s (a q.2) q.1‖ₑ ^ γ := by
    refine Measurable.pow_const (Measurable.eNorm ?_) _
    unfold Sm
    refine Finset.measurable_fun_sum _ fun i _ ↦ ((hmE (hf.ct n i)).comp measurable_snd).mul ?_
    exact continuous_ch.measurable.comp (Continuous.measurable (by fun_prop))
  have hjy (s : Finset (ℤ × ℤ)) : Measurable fun x ↦ ∫⁻ y in B, ‖Sm φ n s (a x) y‖ₑ ^ γ :=
    (hjm s).lintegral_prod_left'
  have hm1 (i : ℤ × ℤ) : Measurable fun x ↦ ‖a x i‖ₑ ^ γ := (hmE (hf.ct n i)).eNorm.pow_const _
  have hm2 (q : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : Measurable fun x ↦
      (‖a x q.1‖ₑ * ‖a x q.2.1‖ₑ * ‖a x q.2.2‖ₑ) ^ (γ / 3) :=
    (((hmE (hf.ct n _)).eNorm.mul (hmE (hf.ct n _)).eNorm).mul
      (hmE (hf.ct n _)).eNorm).pow_const _
  have hs0 := Finset.measurable_fun_sum (Gd m) fun J _ ↦ hjy (cl k (Gd n) J)
  have hs1 := Finset.measurable_fun_sum (Gd n) fun i _ ↦ hm1 i
  have hs2 := Finset.measurable_fun_sum (TrS p n) fun q _ ↦ hm2 q
  have hco (J : ℤ × ℤ) (hJ : J ∈ Gd m) :
      ∫⁻ x in slab (2 * X), ∫⁻ y in B, ‖Sm φ n (cl k (Gd n) J) (a x) y‖ₑ ^ γ ≤
        ENNReal.ofReal ((m : ℝ) ^ (4 - 2 * γ)) * Sg γ X * V := by
    calc _ = ∫⁻ y in B, ∫⁻ x in slab (2 * X), ‖Sm φ n (cl k (Gd n) J) (a x) y‖ₑ ^ γ :=
          (lintegral_lintegral_swap (hjm _).aemeasurable).symm
      _ ≤ ∫⁻ _y in B, ENNReal.ofReal ((m : ℝ) ^ (4 - 2 * γ)) * Sg γ X :=
          lintegral_mono fun y ↦ Eg_coarse_le hγ0 hA hm hk hmk hf hJ y hX
      _ = _ := setLIntegral_const _ _
  have hfi (i : ℤ × ℤ) (hi : i ∈ Gd n) : ∫⁻ x in slab (2 * X), ‖a x i‖ₑ ^ γ ≤
      ENNReal.ofReal ((n : ℝ) ^ (4 - 2 * γ)) * Sg γ X := by
    refine Eg_cell_le hγ0 hA (gc_norm hn0 hi) hn2 (hf.ct n i).meas (hf.ct n i).le
      (fun η hη ↦ ?_) hX
    by_contra hne
    obtain ⟨h1, -⟩ := ct_ne hne
    have h2 := ix_bounds hn0 (gc n i + ((n : ℝ)⁻¹ : ℝ) • η)
    rw [h1] at h2
    apply hη
    have h3 (u v : ℝ) : n * (u + (n : ℝ)⁻¹ * v - u) = v := by field_simp; ring
    simpa only [Q0, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, h3] using h2
  calc _ = ∫⁻ x in slab (2 * X), ∫⁻ y in B, ‖Sm φ n (Gd n) (a x) y‖ₑ ^ γ :=
        lintegral_lintegral_swap (hjm _).aemeasurable
    _ ≤ ∫⁻ x in slab (2 * X), (2560000 *
        (∑ J ∈ Gd m, ∫⁻ y in B, ‖Sm φ n (cl k (Gd n) J) (a x) y‖ₑ ^ γ) +
        V * (ENNReal.ofReal (cK m * (n : ℝ) ^ (γ / 2 - 1)) * (∑ i ∈ Gd n, ‖a x i‖ₑ ^ γ) +
          ENNReal.ofReal ((n : ℝ) ^ (4 * γ)) *
            ∑ q ∈ TrS p n, (‖a x q.1‖ₑ * ‖a x q.2.1‖ₑ * ‖a x q.2.2‖ₑ) ^ (γ / 3))) :=
        lintegral_mono fun x ↦ lintegral_Sm_le hγ hγ4 hA hm0 hk hmk (a x)
    _ = 2560000 * (∑ J ∈ Gd m, ∫⁻ x in slab (2 * X),
          ∫⁻ y in B, ‖Sm φ n (cl k (Gd n) J) (a x) y‖ₑ ^ γ) +
        V * (ENNReal.ofReal (cK m * (n : ℝ) ^ (γ / 2 - 1)) *
          (∑ i ∈ Gd n, ∫⁻ x in slab (2 * X), ‖a x i‖ₑ ^ γ) +
          ENNReal.ofReal ((n : ℝ) ^ (4 * γ)) * ∑ q ∈ TrS p n, ∫⁻ x in slab (2 * X),
            (‖a x q.1‖ₑ * ‖a x q.2.1‖ₑ * ‖a x q.2.2‖ₑ) ^ (γ / 3)) := by
        rw [lintegral_add_left (hs0.const_mul _), lintegral_const_mul _ hs0,
          lintegral_const_mul' _ _ hVt, lintegral_add_left (hs1.const_mul _),
          lintegral_const_mul _ hs1, lintegral_const_mul _ hs2,
          lintegral_finsetSum _ fun J _ ↦ hjy (cl k (Gd n) J),
          lintegral_finsetSum _ fun i _ ↦ hm1 i, lintegral_finsetSum _ fun q _ ↦ hm2 q]
    _ ≤ 2560000 * (∑ _J ∈ Gd m, ENNReal.ofReal ((m : ℝ) ^ (4 - 2 * γ)) * Sg γ X * V) +
        V * (ENNReal.ofReal (cK m * (n : ℝ) ^ (γ / 2 - 1)) *
          (∑ _i ∈ Gd n, ENNReal.ofReal ((n : ℝ) ^ (4 - 2 * γ)) * Sg γ X) +
          ENNReal.ofReal ((n : ℝ) ^ (4 * γ)) * ∑ _q ∈ Gd n ×ˢ Gd n ×ˢ Gd n, Wb) := by
        gcongr with J hJ i hi
        · exact hco J hJ
        · exact hfi i hi
        · exact (Finset.sum_le_sum hW).trans
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          nsmul_eq_mul]
        have h1 : ENNReal.ofReal (2560000 * (m : ℝ) ^ (6 - 2 * γ)) =
            2560000 * (((Gd m).card : ℝ≥0∞) * ENNReal.ofReal ((m : ℝ) ^ (4 - 2 * γ))) := by
          rw [card_Gd_mul hm0, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          congr 3; ring
        have h2 : ENNReal.ofReal (cK m * (n : ℝ) ^ (5 - 3 / 2 * γ)) =
            ENNReal.ofReal (cK m * (n : ℝ) ^ (γ / 2 - 1)) *
              (((Gd n).card : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ) ^ (4 - 2 * γ))) := by
          rw [card_Gd_mul hn0, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
            ← Real.rpow_add hn']
          congr 3; ring
        rw [h1, h2]; ring

/-- The recursive inequality for the best constant. -/
private theorem Sg_rec {γ : ℝ} (hγ : 10 / 3 ≤ γ) (hγ4 : γ ≤ 4) {m k n : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (hmk : n = m * k) : ∃ W : ℝ≥0∞, W ≠ ⊤ ∧ ∀ X : ℝ, 1 / 128 * n ≤ X →
    Sg γ X ≤ (ENNReal.ofReal (1 / 4) + 8 * (ENNReal.ofReal (2560000 * (m : ℝ) ^ (6 - 2 * γ)) +
      ENNReal.ofReal (cK m * (n : ℝ) ^ (5 - 3 / 2 * γ)))) * Sg γ X + W := by
  have hγ0 : 0 ≤ γ := by linarith
  have hn : 2 ≤ n := hmk ▸ hm.trans (Nat.le_mul_of_pos_right m hk)
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨Wb, hWb, hbroad⟩ := exists_broad hγ n hn
  refine ⟨8 * (ENNReal.ofReal ((n : ℝ) ^ (4 * γ)) *
    (((Gd n ×ˢ Gd n ×ˢ Gd n).card : ℝ≥0∞) * Wb)), ENNReal.mul_ne_top (by simp)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hWb)),
      fun X hX ↦ ?_⟩
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  refine iSup_le fun φ ↦ iSup_le fun p ↦ iSup_le fun P ↦ iSup_le fun f ↦ iSup_le fun hA ↦
    iSup_le fun hf ↦ ?_
  have hmain := lintegral_main_le (by linarith) hγ4 hA hm hk hmk hf hX0
    fun q hq ↦ hbroad hA hf q hq (2 * X)
  set B := bx (1 / 128 * n) with hB
  set V := volume B with hV
  have hVe : V = ENNReal.ofReal (8 * (1 / 128 * n) ^ 3) := volume_bx (by positivity)
  have hV0 : V ≠ 0 := by rw [hVe]; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hVt : V ≠ ⊤ := by rw [hVe]; exact ENNReal.ofReal_ne_top
  have hmE {g : ℂ → ℂ} (hg : Un g) : Measurable (Ex φ g) := measurable_Ex hA.cont hg.meas
  have := isAddRightInvariant_prod
  set I : ℂ × ℝ → ℝ≥0∞ := fun y ↦
    ∫⁻ x in slab (2 * X), ‖Sm φ n (Gd n) (fun i ↦ Ex φ (ct n i f) x) y‖ₑ ^ γ with hI
  -- the averaged inequality for a fixed shift
  have hshift : ∀ y ∈ B, Eg γ φ f X ≤ 8 * I y + ENNReal.ofReal (1 / 4) * Sg γ X := by
    intro y hy
    obtain ⟨g, hg, hgE⟩ := exists_err hA hn hf hy
    have h1 : Eg γ φ f X ≤ ∫⁻ x in slab (2 * X), ‖Ex φ f (x + y)‖ₑ ^ γ := by
      rw [Eg, ← lintegral_indicator (measurableSet_slab X), ← lintegral_indicator
        (measurableSet_slab _), ← lintegral_add_right_eq_self _ y]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x + y ∈ slab X
      · have hx2 : x ∈ slab (2 * X) := by
          have h2 : |x.2 + y.2| ≤ X := hx
          have h3 : |y.2| ≤ 1 / 128 * n := hy.2.2
          have h4 := abs_sub (x.2 + y.2) y.2
          rw [add_sub_cancel_right] at h4
          change |x.2| ≤ 2 * X
          linarith
        rw [indicator_of_mem hx, indicator_of_mem hx2]
      · rw [indicator_of_notMem hx]; exact zero_le
    have h28 : (2 : ℝ≥0∞) ^ (γ - 1) ≤ 8 := by
      calc (2 : ℝ≥0∞) ^ (γ - 1) ≤ 2 ^ (3 : ℝ) :=
            ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 8 := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]; norm_num
    have h4 : ‖(4⁻¹ : ℂ)‖ₑ ^ γ ≤ ENNReal.ofReal (1 / 64) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hγ0]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : ‖(4⁻¹ : ℂ)‖ = 4⁻¹ := by simp
      rw [h5]
      calc (4⁻¹ : ℝ) ^ γ ≤ 4⁻¹ ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        _ = 1 / 64 := by norm_num
    have hIm : Measurable fun x ↦ ‖Sm φ n (Gd n) (fun i ↦ Ex φ (ct n i f) x) y‖ₑ ^ γ := by
      refine Measurable.pow_const (Measurable.eNorm ?_) _
      unfold Sm
      exact Finset.measurable_fun_sum _ fun i _ ↦ (hmE (hf.ct n i)).mul_const _
    refine h1.trans ?_
    calc ∫⁻ x in slab (2 * X), ‖Ex φ f (x + y)‖ₑ ^ γ
      _ ≤ ∫⁻ x in slab (2 * X), 8 * (‖Sm φ n (Gd n) (fun i ↦ Ex φ (ct n i f) x) y‖ₑ ^ γ +
          ENNReal.ofReal (1 / 64) * ‖Ex φ g x‖ₑ ^ γ) := by
          refine lintegral_mono fun x ↦ ?_
          simp only
          rw [hgE x]
          refine (ENNReal.rpow_le_rpow (eNorm_add_le _ _) hγ0).trans ?_
          refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by linarith)).trans ?_
          rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hγ0]
          gcongr
      _ = 8 * (I y + ENNReal.ofReal (1 / 64) * Eg γ φ g (2 * X)) := by
          rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left hIm,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rfl
      _ ≤ 8 * (I y + ENNReal.ofReal (1 / 64) * (2 * Sg γ X)) := by
          gcongr; exact Eg_two_le hA hg X
      _ = 8 * I y + ENNReal.ofReal (1 / 4) * Sg γ X := by
          have h16 : (8 : ℝ≥0∞) * ENNReal.ofReal (1 / 64) * 2 = ENNReal.ofReal (1 / 4) := by
            rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp,
              show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
            norm_num
          rw [mul_add, ← h16]; ring
  generalize ENNReal.ofReal (2560000 * (m : ℝ) ^ (6 - 2 * γ)) = u₁ at hmain ⊢
  generalize ENNReal.ofReal (cK m * (n : ℝ) ^ (5 - 3 / 2 * γ)) = u₂ at hmain ⊢
  generalize ENNReal.ofReal ((n : ℝ) ^ (4 * γ)) *
    (((Gd n ×ˢ Gd n ×ˢ Gd n).card : ℝ≥0∞) * Wb) = w at hmain ⊢
  refine (ENNReal.mul_le_mul_iff_right hV0 hVt).1 ?_
  calc V * Eg γ φ f X = ∫⁻ _y in B, Eg γ φ f X := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y in B, (8 * I y + ENNReal.ofReal (1 / 4) * Sg γ X) :=
        setLIntegral_mono' (measurableSet_bx _) hshift
    _ = 8 * (∫⁻ y in B, I y) + ENNReal.ofReal (1 / 4) * Sg γ X * V := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp),
          setLIntegral_const]
    _ ≤ 8 * (V * ((u₁ + u₂) * Sg γ X + w)) + ENNReal.ofReal (1 / 4) * Sg γ X * V := by
        gcongr
    _ = _ := by ring

/-- The global extension estimate for admissible phases. -/
private theorem exists_global {γ : ℝ} (hγ : 10 / 3 < γ) (hγ4 : γ ≤ 4) : ∃ W : ℝ≥0∞, W ≠ ⊤ ∧
    ∀ {φ : ℂ → ℝ} {p : ℂ → ℂ} {P : ℂ → ℂ →L[ℝ] ℂ},
      Adm φ p P → ∀ {f : ℂ → ℂ}, Un f → ∫⁻ y, ‖Ex φ f y‖ₑ ^ γ ≤ W := by
  have hlim (c r : ℝ) (hr : r < 0) :
      ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ^ r < 1 / 64 := by
    have h : Filter.Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ r) Filter.atTop (nhds (c * 0)) := by
      have h1 := (tendsto_rpow_neg_atTop (neg_pos.2 hr)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      rw [neg_neg] at h1
      exact h1.const_mul c
    rw [mul_zero] at h
    exact h.eventually_lt_const (by norm_num)
  obtain ⟨m, hm1, hm2⟩ := ((hlim 2560000 (6 - 2 * γ) (by linarith)).and
    (Filter.eventually_ge_atTop 2)).exists
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim (cK m) (5 - 3 / 2 * γ) (by linarith))
  have hn1 := hN (m * (N + 1)) ((Nat.le_succ N).trans (Nat.le_mul_of_pos_left _ (by omega)))
  obtain ⟨W, hW, hrec⟩ := Sg_rec hγ.le hγ4 hm2 N.succ_pos rfl
  set n := m * (N + 1) with hn
  have hbd (X : ℝ) (hX : 1 / 128 * n ≤ X) : Sg γ X ≤ 2 * W := by
    have h1 := hrec X hX
    have h2 : ENNReal.ofReal (1 / 4) + 8 * (ENNReal.ofReal (2560000 * (m : ℝ) ^ (6 - 2 * γ)) +
        ENNReal.ofReal (cK m * (n : ℝ) ^ (5 - 3 / 2 * γ))) ≤ 2⁻¹ := by
      have h3 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
      calc _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal 8 * (ENNReal.ofReal (1 / 64) +
            ENNReal.ofReal (1 / 64)) := by
            rw [ENNReal.ofReal_ofNat]
            gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
              h3]
            norm_num
    have h5 : Sg γ X ≤ 2⁻¹ * Sg γ X + W := h1.trans (by gcongr)
    have hf := Sg_ne_top (γ := γ) (by linarith) X
    lift Sg γ X to NNReal using hf with s
    lift W to NNReal using hW with w
    have h6 : (s : ℝ≥0∞) ≤ ((2⁻¹ * s + w : NNReal) : ℝ≥0∞) := by
      push_cast; exact h5
    rw [ENNReal.coe_le_coe] at h6
    have h7 : (s : ℝ) ≤ 2⁻¹ * s + w := by exact_mod_cast h6
    have h8 : s ≤ 2 * w := by
      rw [← NNReal.coe_le_coe]; push_cast; linarith
    exact_mod_cast h8
  refine ⟨2 * W, ENNReal.mul_ne_top (by simp) hW, fun {φ p P} hA {f} hf ↦ ?_⟩
  have hU : ⋃ k : ℕ, slab k = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_ge |y.2|
    exact mem_iUnion.2 ⟨k, hk⟩
  have hmono : Monotone fun k : ℕ ↦ slab (k : ℝ) := fun a b hab ↦ slab_mono (by exact_mod_cast hab)
  rw [← setLIntegral_univ, ← hU, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  refine iSup_le fun k ↦ ?_
  have h1 := (le_Sg hA hf (max (k : ℝ) (1 / 128 * n))).trans (hbd _ (le_max_right _ _))
  exact (lintegral_mono_set (slab_mono (le_max_left _ _))).trans h1

/-- The square root of `1 - x` is close to `1` for small `x`. -/
private theorem sqrt_facts {x : ℝ} (hx : |x| ≤ 1 / 100) : 99 / 100 ≤ Real.sqrt (1 - x) ∧
    Real.sqrt (1 - x) ≤ 101 / 100 := by
  rw [abs_le] at hx
  constructor
  · exact Real.le_sqrt_of_sq_le (by nlinarith)
  · exact Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩

/-- The radial profile of the rescaled cap. -/
private def sφ (ξ : ℂ) : ℝ := 10000 * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / 10000))

/-- The gradient of the rescaled cap. -/
private def sp (ξ : ℂ) : ℂ := (Real.sqrt (1 - ‖ξ‖ ^ 2 / 10000))⁻¹ • ξ

/-- The Hessian of the rescaled cap. -/
private def sP (ξ : ℂ) : ℂ →L[ℝ] ℂ :=
  (Real.sqrt (1 - ‖ξ‖ ^ 2 / 10000))⁻¹ • ContinuousLinearMap.id ℝ ℂ +
    ((Real.sqrt (1 - ‖ξ‖ ^ 2 / 10000))⁻¹ ^ 3 / 10000) •
      (innerSL ℝ ξ).smulRight ξ

private theorem adm_sphere : Adm sφ sp sP := by
  have hw {ξ : ℂ} (hξ : ‖ξ‖ < 4) : 0 < 1 - ‖ξ‖ ^ 2 / 10000 := by nlinarith [norm_nonneg ξ]
  have hw2 {ξ : ℂ} (hξ : ‖ξ‖ < 4) : |‖ξ‖ ^ 2 / 10000| ≤ 1 / 100 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith [norm_nonneg ξ]
  have hrc : Continuous fun ξ : ℂ ↦ Real.sqrt (1 - ‖ξ‖ ^ 2 / 10000) := by fun_prop
  have hrd {ξ : ℂ} (hξ : ‖ξ‖ < 4) : HasFDerivAt (fun ξ : ℂ ↦ Real.sqrt (1 - ‖ξ‖ ^ 2 / 10000))
      (-((Real.sqrt (1 - ‖ξ‖ ^ 2 / 10000))⁻¹ / 10000) • innerSL ℝ ξ) ξ := by
    have h1 : HasFDerivAt (fun ξ : ℂ ↦ ‖ξ‖ ^ 2) (2 • innerSL ℝ ξ) ξ :=
      (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt
    have h2 := ((h1.mul_const (10000 : ℝ)⁻¹).const_sub 1).sqrt (by
      have := hw hξ; rw [div_eq_mul_inv] at this; exact this.ne')
    simp only [← div_eq_mul_inv] at h2
    refine h2.congr_fderiv ?_
    ext v
    simp only [smul_apply, neg_apply, smul_eq_mul,
      innerSL_apply_apply, nsmul_eq_mul]
    have := (Real.sqrt_pos.2 (hw hξ)).ne'
    field_simp
    norm_num
  refine ⟨?_, ?_, fun v ↦ ?_, ?_, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, ?_⟩
  · unfold sφ; fun_prop
  · exact (hrc.measurable.inv).smul measurable_id
  · have h1 : Measurable fun ξ : ℂ ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2 / 10000))⁻¹ := hrc.measurable.inv
    have h2 : Continuous fun ξ : ℂ ↦ ⟪ξ, v⟫ := by fun_prop
    have h3 : (fun ξ ↦ sP ξ v) = fun ξ ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2 / 10000))⁻¹ • v +
        ((Real.sqrt (1 - ‖ξ‖ ^ 2 / 10000))⁻¹ ^ 3 / 10000) • (⟪ξ, v⟫ • ξ) := by
      ext ξ; simp [sP]
    rw [h3]
    exact (h1.smul_const v).add (((h1.pow_const 3).div_const _).smul
      (h2.measurable.smul measurable_id))
  · have h1 : ContinuousOn (fun ξ : ℂ ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2 / 10000))⁻¹) {ξ | ‖ξ‖ < 4} :=
      hrc.continuousOn.inv₀ fun ξ hξ ↦ (Real.sqrt_pos.2 (hw hξ)).ne'
    have h2 : Continuous fun ξ : ℂ ↦ (innerSL ℝ ξ).smulRight ξ :=
      ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ).continuous₂).comp
        ((innerSL ℝ).continuous.prodMk continuous_id)
    exact (h1.smul continuousOn_const).add (((h1.pow 3).div_const _).smul h2.continuousOn)
  · have h1 := ((hrd hξ).const_sub 1).const_mul 10000
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, neg_apply, smul_eq_mul,
      innerSL_apply_apply, sp, real_inner_smul_left]
    ring
  · have h0 := (Real.sqrt_pos.2 (hw hξ)).ne'
    have h1 : HasFDerivAt (fun ξ : ℂ ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2 / 10000))⁻¹)
        (((Real.sqrt (1 - ‖ξ‖ ^ 2 / 10000))⁻¹ ^ 3 / 10000) • innerSL ℝ ξ) ξ := by
      refine ((hasDerivAt_inv h0).comp_hasFDerivAt ξ (hrd hξ)).congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
      field_simp
    refine (h1.smul (hasFDerivAt_id ξ)).congr_fderiv ?_
    ext v
    simp [sP, mul_assoc]
  · obtain ⟨h1, h2⟩ := sqrt_facts (hw2 hξ)
    set r := Real.sqrt (1 - ‖ξ‖ ^ 2 / 10000) with hr
    have hr0 : 0 < r := by linarith
    have hw3 : ‖ξ‖ ^ 2 ≤ 16 := by nlinarith [norm_nonneg ξ]
    have hrs : 998 / 1000 ≤ r := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith
    have hr1 : r ≤ 1 := Real.sqrt_le_one.2 (by have : 0 ≤ ‖ξ‖ ^ 2 / 10000 := by positivity
                                               linarith)
    have hi1 : r⁻¹ ≤ 1003 / 1000 := by
      rw [inv_le_comm₀ hr0 (by norm_num)]; norm_num; linarith
    have hi2 : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).2 hr1
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have h3 : (sP ξ - ContinuousLinearMap.id ℝ ℂ) v =
        (r⁻¹ - 1) • v + (r⁻¹ ^ 3 / 10000) • (⟪ξ, v⟫ • ξ) := by
      simp only [sP, ← hr, sub_apply, add_apply,
        smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, sub_smul, one_smul]
      abel
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    have h4 := abs_real_inner_le_norm ξ v
    have h5 : |⟪ξ, v⟫| * ‖ξ‖ ≤ 16 * ‖v‖ := by
      calc _ ≤ ‖ξ‖ * ‖v‖ * ‖ξ‖ := by gcongr
        _ = ‖ξ‖ ^ 2 * ‖v‖ := by ring
        _ ≤ _ := by gcongr
    have h6 : r⁻¹ ^ 3 ≤ 2 := by
      calc _ ≤ (1003 / 1000 : ℝ) ^ 3 := by gcongr
        _ ≤ 2 := by norm_num
    calc _ ≤ (3 / 1000) * ‖v‖ + 2 / 10000 * (16 * ‖v‖) := by
          gcongr; linarith
      _ ≤ _ := by linarith [norm_nonneg v]
  · simp [sp]

/-- The cap of the sphere around the north pole. -/
private def s0 (ξ : ℂ) : AmbientSpace :=
  WithLp.toLp 2 ![ξ.re / 100, ξ.im / 100, Real.sqrt (1 - ‖ξ‖ ^ 2 / 10000)]

private theorem continuous_s0 : Continuous s0 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Complex.continuous_re.div_const _
  · exact Complex.continuous_im.div_const _
  · change Continuous fun ξ : ℂ ↦ Real.sqrt (1 - ‖ξ‖ ^ 2 / 10000)
    fun_prop

private theorem norm_Q0 {ξ : ℂ} (h : ξ ∈ Q0) : ‖ξ‖ ≤ 1 := by
  have := box_norm (Q0_sub_box h); rw [sub_zero] at this; linarith

private theorem lipschitz_s0 : LipschitzOnWith 1 s0 Q0 := by
  refine LipschitzOnWith.of_dist_le_mul fun ξ hξ η hη ↦ ?_
  have h1 := norm_Q0 hξ
  have h2 := norm_Q0 hη
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hw (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) : |‖ζ‖ ^ 2 / 10000| ≤ 1 / 100 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith [norm_nonneg ζ]
  obtain ⟨a1, -⟩ := sqrt_facts (hw ξ h1)
  obtain ⟨a2, -⟩ := sqrt_facts (hw η h2)
  set r := Real.sqrt (1 - ‖ξ‖ ^ 2 / 10000) with hr
  set r' := Real.sqrt (1 - ‖η‖ ^ 2 / 10000) with hr'
  have e1 : r ^ 2 = 1 - ‖ξ‖ ^ 2 / 10000 := Real.sq_sqrt (by nlinarith [norm_nonneg ξ])
  have e2 : r' ^ 2 = 1 - ‖η‖ ^ 2 / 10000 := Real.sq_sqrt (by nlinarith [norm_nonneg η])
  have h3 : |‖ξ‖ - ‖η‖| ≤ ‖ξ - η‖ := abs_norm_sub_norm_le ξ η
  have h4 : |r - r'| ≤ ‖ξ - η‖ / 100 := by
    have e3 : (r - r') * (r + r') = (‖η‖ - ‖ξ‖) * (‖η‖ + ‖ξ‖) / 10000 := by
      linear_combination e1 - e2
    have e4 : |r - r'| * (r + r') = |‖ξ‖ - ‖η‖| * (‖η‖ + ‖ξ‖) / 10000 := by
      rw [← abs_of_pos (show 0 < r + r' by linarith), ← abs_mul, e3, abs_div, abs_mul,
        abs_sub_comm ‖ξ‖, abs_of_nonneg (show 0 ≤ ‖η‖ + ‖ξ‖ by positivity)]
      norm_num
    have e5 : |‖ξ‖ - ‖η‖| * (‖η‖ + ‖ξ‖) ≤ ‖ξ - η‖ * 2 := by
      gcongr; linarith
    have e6 := abs_nonneg (r - r')
    have e7 := norm_nonneg (ξ - η)
    nlinarith
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h5 : ‖ξ - η‖ ^ 2 = (ξ.re - η.re) ^ 2 + (ξ.im - η.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have h6 : (r - r') ^ 2 ≤ (‖ξ - η‖ / 100) ^ 2 := by
    rw [← sq_abs]; gcongr
  have h7 : (s0 ξ - s0 η) 0 = (ξ.re - η.re) / 100 := by simp [s0]; ring
  have h8 : (s0 ξ - s0 η) 1 = (ξ.im - η.im) / 100 := by simp [s0]; ring
  have h9 : (s0 ξ - s0 η) 2 = r - r' := by simp [s0, hr, hr']
  rw [h7, h8, h9]
  nlinarith [sq_nonneg (ξ.re - η.re), sq_nonneg (ξ.im - η.im)]

/-- The measure on a cap is dominated by the parameter measure. -/
private theorem surface_cap_le (U : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace) {A : Set AmbientSpace}
    (hA : A ⊆ (fun ξ ↦ U (s0 ξ)) '' Q0) (hm : MeasurableSet A) :
    surfaceMeasure A ≤ (Measure.map (fun ξ ↦ U (s0 ξ)) (volume.restrict Q0)) A := by
  have hc : Continuous fun ξ ↦ U (s0 ξ) := U.continuous.comp continuous_s0
  rw [Measure.map_apply hc.measurable hm, Measure.restrict_apply (hc.measurable hm)]
  set S := (fun ξ ↦ U (s0 ξ)) ⁻¹' A ∩ Q0 with hS
  have hAS : A ⊆ (fun ξ ↦ U (s0 ξ)) '' S := fun x hx ↦ by
    obtain ⟨ξ, hξ, rfl⟩ := hA hx
    exact ⟨ξ, ⟨hx, hξ⟩, rfl⟩
  have hL : LipschitzOnWith 1 (fun ξ ↦ U (s0 ξ)) S := by
    have h0 : LipschitzOnWith 1 s0 S := lipschitz_s0.mono inter_subset_right
    have := U.isometry.lipschitzWith.comp_lipschitzOnWith h0
    simpa only [mul_one, Function.comp_def] using this
  have h1 : (Measure.hausdorffMeasure 2 : Measure AmbientSpace) A ≤
      (Measure.hausdorffMeasure 2 : Measure ℂ) S := by
    refine (measure_mono hAS).trans ?_
    simpa using hL.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2)
  calc surfaceMeasure A ≤ Measure.euclideanHausdorffMeasure 2 A := Measure.restrict_apply_le _ _
    _ ≤ (Measure.euclideanHausdorffMeasure 2 : Measure ℂ) S := by
        rw [Measure.euclideanHausdorffMeasure_def, Measure.euclideanHausdorffMeasure_def]
        simp only [smul_apply]
        exact smul_le_smul_of_nonneg_left (by exact_mod_cast h1) zero_le
    _ = volume S := by
        have h2 := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℂ)
        rw [Complex.finrank_real_complex] at h2
        rw [h2]

/-- The linear change of variables between ambient space and space-time. -/
private def Lq : AmbientSpace ≃ₗ[ℝ] ℂ × ℝ where
  toFun z := (⟨z 0 / 100, z 1 / 100⟩, -(z 2 / 10000))
  map_add' z w := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp <;> ring
  map_smul' c z := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp <;> ring
  invFun q := WithLp.toLp 2 ![100 * q.1.re, 100 * q.1.im, -(10000 * q.2)]
  left_inv z := by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv q := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp
    · simp
    · change -(-(10000 * q.2) / 10000) = q.2; ring

/-- The phase of the sphere in the chart. -/
private theorem inner_s0 (ξ : ℂ) (z : AmbientSpace) :
    ⟪s0 ξ, z⟫ = z 2 + ((Lq z).2 * sφ ξ + ⟪(Lq z).1, ξ⟫) := by
  have h1 : ⟪(Lq z).1, ξ⟫ = z 0 / 100 * ξ.re + z 1 / 100 * ξ.im := by
    rw [Complex.inner]; simp [Lq]; ring
  have h2 : (Lq z).2 = -(z 2 / 10000) := rfl
  have h3 : ⟪s0 ξ, z⟫ = z 0 * (ξ.re / 100) + z 1 * (ξ.im / 100) +
      z 2 * Real.sqrt (1 - ‖ξ‖ ^ 2 / 10000) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [s0]
  rw [h1, h2, h3, sφ]; ring

/-- Points of the sphere close to a given one lie in the corresponding rotated cap. -/
private theorem exists_cap {v : AmbientSpace} (hv : v ∈ unitSphere) :
    ∃ U : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace,
      Metric.ball v (1 / 300) ∩ unitSphere ⊆ (fun ξ ↦ U (s0 ξ)) '' Q0 := by
  have hs0 : s0 0 = WithLp.toLp 2 ![0, 0, 1] := by simp [s0]
  have hn0 : ‖s0 0‖ = 1 := by
    rw [hs0, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp
  have hv1 : ‖v‖ = 1 := by simpa [unitSphere] using hv
  set U := Submodule.reflection (ℝ ∙ (s0 0 - v))ᗮ with hU
  have hUe : U (s0 0) = v := Submodule.reflection_sub (hn0.trans hv1.symm)
  refine ⟨U, fun x hx ↦ ?_⟩
  have hx1 : ‖x‖ = 1 := by simpa [unitSphere] using hx.2
  set y := U.symm x with hy
  have hyx : U y = x := U.apply_symm_apply x
  have hy1 : ‖y‖ = 1 := by rw [hy, LinearIsometryEquiv.norm_map, hx1]
  have hd : ‖y - s0 0‖ < 1 / 300 := by
    rw [← U.norm_map, map_sub, hyx, hUe, ← dist_eq_norm]; exact hx.1
  have hc (i : Fin 3) : |y i - s0 0 i| < 1 / 300 := by
    refine lt_of_le_of_lt ?_ hd
    simpa using PiLp.norm_apply_le (y - s0 0) i
  have h0 : |y 0| < 1 / 300 := by simpa [hs0] using hc 0
  have h1 : |y 1| < 1 / 300 := by simpa [hs0] using hc 1
  have h2 : |y 2 - 1| < 1 / 300 := by simpa [hs0] using hc 2
  rw [abs_lt] at h0 h1 h2
  have hsq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq y
    rw [hy1, Fin.sum_univ_three] at this
    linarith
  refine ⟨⟨100 * y 0, 100 * y 1⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · change -(1 / 2) ≤ 100 * y 0; linarith
  · change 100 * y 0 < 1 / 2; linarith
  · change -(1 / 2) ≤ 100 * y 1; linarith
  · change 100 * y 1 < 1 / 2; linarith
  · have h3 : ‖(⟨100 * y 0, 100 * y 1⟩ : ℂ)‖ ^ 2 = 10000 * (y 0 ^ 2 + y 1 ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h4 : Real.sqrt (1 - ‖(⟨100 * y 0, 100 * y 1⟩ : ℂ)‖ ^ 2 / 10000) = y 2 := by
      rw [h3, show 1 - 10000 * (y 0 ^ 2 + y 1 ^ 2) / 10000 = y 2 ^ 2 by linarith]
      exact Real.sqrt_sq (by linarith)
    change U (s0 _) = x
    rw [← hyx]
    congr 1
    ext i
    fin_cases i
    · simp [s0]
    · simp [s0]
    · simpa [s0] using h4

/-- A finite measure whose extension operator maps bounded functions to `L^γ`. -/
private def Ok (γ : ℝ) (ν : Measure AmbientSpace) : Prop :=
  IsFiniteMeasure ν ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : AmbientSpace → ℂ, Measurable h →
    (∀ v, ‖h v‖ ≤ 1) → eLpNorm (fun x ↦ ∫ v, ch ⟪v, x⟫ * h v ∂ν) (ENNReal.ofReal γ) volume ≤ C

private theorem integrable_ch_mul {ν : Measure AmbientSpace} [IsFiniteMeasure ν]
    {h : AmbientSpace → ℂ}
    (hm : Measurable h) (hb : ∀ v, ‖h v‖ ≤ 1) (x : AmbientSpace) :
    Integrable (fun v ↦ ch ⟪v, x⟫ * h v) ν := by
  refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun v ↦ ?_)
  · have h1 : Measurable fun v : AmbientSpace ↦ ch ⟪v, x⟫ :=
      continuous_ch.measurable.comp (Continuous.measurable (by fun_prop))
    exact (h1.mul hm).aestronglyMeasurable
  · rw [norm_mul, norm_ch, one_mul]; exact hb v

private theorem Ok.add {γ : ℝ} (hγ : 1 ≤ γ) {ν ν' : Measure AmbientSpace} (h : Ok γ ν)
    (h' : Ok γ ν') :
    Ok γ (ν + ν') := by
  obtain ⟨hf, C, hC, hE⟩ := h
  obtain ⟨hf', C', hC', hE'⟩ := h'
  refine ⟨inferInstance, C + C', ENNReal.add_ne_top.2 ⟨hC, hC'⟩, fun g hg hg1 ↦ ?_⟩
  have h1 : (fun x ↦ ∫ v, ch ⟪v, x⟫ * g v ∂(ν + ν')) =
      (fun x ↦ ∫ v, ch ⟪v, x⟫ * g v ∂ν) + fun x ↦ ∫ v, ch ⟪v, x⟫ * g v ∂ν' := by
    ext x
    exact integral_add_measure (integrable_ch_mul hg hg1 x) (integrable_ch_mul hg hg1 x)
  rw [h1]
  refine (eLpNorm_add_le ?_).trans (add_le_add (hE g hg hg1) (hE' g hg hg1))
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hγ

/-- The extension operator of a small piece of the sphere. -/
private theorem ok_piece {γ : ℝ} (hγ : 10 / 3 < γ) (hγ4 : γ ≤ 4) {v : AmbientSpace}
    (hv : v ∈ unitSphere)
    {A : Set AmbientSpace} (hA : MeasurableSet A) (hAb : A ⊆ Metric.ball v (1 / 300)) :
    Ok γ (surfaceMeasure.restrict A) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨U, hU⟩ := exists_cap hv
  obtain ⟨W, hW, hglob⟩ := exists_global hγ hγ4
  have hSm : MeasurableSet unitSphere := Metric.isClosed_sphere.measurableSet
  have hQm : MeasurableSet Q0 := by
    have h1 : MeasurableSet {ξ : ℂ | -(1 / 2) ≤ ξ.re} :=
      measurableSet_le measurable_const Complex.measurable_re
    have h2 : MeasurableSet {ξ : ℂ | ξ.re < 1 / 2} :=
      measurableSet_lt Complex.measurable_re measurable_const
    have h3 : MeasurableSet {ξ : ℂ | -(1 / 2) ≤ ξ.im} :=
      measurableSet_le measurable_const Complex.measurable_im
    have h4 : MeasurableSet {ξ : ℂ | ξ.im < 1 / 2} :=
      measurableSet_lt Complex.measurable_im measurable_const
    exact (h1.inter h2).inter (h3.inter h4)
  have hQv : volume Q0 ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_box_ne_top 0 (by norm_num)) (measure_mono Q0_sub_box)
  set k : ℂ → AmbientSpace := fun ξ ↦ U (s0 ξ) with hk
  have hkm : Measurable k := (U.continuous.comp continuous_s0).measurable
  have : IsFiniteMeasure (volume.restrict Q0) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hQv.lt_top⟩
  set ν := Measure.map k (volume.restrict Q0) with hν
  have hνf : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  set μ := surfaceMeasure.restrict A with hμ
  have hμν : μ ≤ ν := by
    refine Measure.le_iff.2 fun B hB ↦ ?_
    rw [hμ, Measure.restrict_apply hB]
    have h1 : surfaceMeasure (B ∩ A) = surfaceMeasure (B ∩ A ∩ unitSphere) := by
      simp only [surfaceMeasure]
      rw [Measure.restrict_apply (hB.inter hA), Measure.restrict_apply ((hB.inter hA).inter hSm),
        inter_assoc _ unitSphere, inter_self]
    rw [h1]
    have h2 : B ∩ A ∩ unitSphere ⊆ (fun ξ ↦ U (s0 ξ)) '' Q0 := fun x hx ↦ hU ⟨hAb hx.1.2, hx.2⟩
    refine (surface_cap_le U h2 ((hB.inter hA).inter hSm)).trans ?_
    exact measure_mono (inter_subset_left.trans inter_subset_left)
  have hμf : IsFiniteMeasure μ := isFiniteMeasure_of_le ν hμν
  -- the density of the piece in the chart
  set ρ : AmbientSpace → ℝ≥0∞ := fun x ↦ min (μ.rnDeriv ν x) 1 with hρ
  have hρm : Measurable ρ := (Measure.measurable_rnDeriv μ ν).min measurable_const
  have hρ1 (x : AmbientSpace) : ρ x ≤ 1 := min_le_right _ _
  have hdens : μ = ν.withDensity ρ := by
    rw [← Measure.withDensity_rnDeriv_eq μ ν (Measure.absolutelyContinuous_of_le hμν)]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_le_one_of_le hμν] with x hx
    exact (min_eq_left hx).symm
  -- the change of variables in ambient space
  let T : AmbientSpace ≃L[ℝ] ℂ × ℝ :=
    U.symm.toContinuousLinearEquiv.trans Lq.toContinuousLinearEquiv
  have hTa (x : AmbientSpace) : T x = Lq (U.symm x) := rfl
  have hTm : Measurable T := T.continuous.measurable
  have : (volume : Measure (ℂ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  obtain ⟨c, hcT⟩ : ∃ c : NNReal, Measure.map T (volume : Measure AmbientSpace) =
      c • (volume : Measure (ℂ × ℝ)) := ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨hμf, (c * W) ^ (1 / γ),
    ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hW), fun h hm hb ↦ ?_⟩
  set g : ℂ → ℂ := Q0.indicator fun ξ ↦ ((ρ (k ξ)).toReal : ℂ) * h (k ξ) with hg
  have hρr (x : AmbientSpace) : ‖((ρ x).toReal : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hρ1 x)
  have hgU : Un g := by
    refine ⟨?_, fun ξ ↦ ?_, fun ξ hξ ↦ indicator_of_notMem hξ _⟩
    · exact ((Complex.measurable_ofReal.comp (hρm.comp hkm).ennreal_toReal).mul
        (hm.comp hkm)).indicator hQm
    · refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [norm_mul]
      exact mul_le_one_real (hρr _) (norm_nonneg _) (hb _)
  have hform (x : AmbientSpace) : ∫ v, ch ⟪v, x⟫ * h v ∂μ =
      ch ((U.symm x) 2) * Ex sφ g (T x) := by
    have hchm : Measurable fun v : AmbientSpace ↦ ch ⟪v, x⟫ :=
      continuous_ch.measurable.comp (Continuous.measurable (by fun_prop))
    have hFm : Measurable fun v ↦ (ρ v).toReal • (ch ⟪v, x⟫ * h v) :=
      hρm.ennreal_toReal.smul (hchm.mul hm)
    calc _ = ∫ v, (ρ v).toReal • (ch ⟪v, x⟫ * h v) ∂ν := by
          rw [hdens]
          exact integral_withDensity_eq_integral_toReal_smul hρm
            (Filter.Eventually.of_forall fun x ↦ (hρ1 x).trans_lt ENNReal.one_lt_top) _
      _ = ∫ ξ in Q0, (ρ (k ξ)).toReal • (ch ⟪k ξ, x⟫ * h (k ξ)) := by
          rw [hν, integral_map hkm.aemeasurable hFm.aestronglyMeasurable]
      _ = ∫ ξ, ch ((U.symm x) 2) * (ch ((T x).2 * sφ ξ + ⟪(T x).1, ξ⟫) * g ξ) := by
          rw [← integral_indicator hQm]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
          by_cases hξ : ξ ∈ Q0
          · simp only [hg, indicator_of_mem hξ]
            have h1 : ⟪k ξ, x⟫ = ⟪s0 ξ, U.symm x⟫ := by
              calc ⟪U (s0 ξ), x⟫ = ⟪U (s0 ξ), U (U.symm x)⟫ := by rw [U.apply_symm_apply]
                _ = _ := U.inner_map_map _ _
            rw [h1, inner_s0, ch_add, hTa, Complex.real_smul]
            ring
          · simp only [hg, indicator_of_notMem hξ, mul_zero]
      _ = _ := by rw [integral_const_mul, Ex_eq]
  have hEm : Measurable (Ex sφ g) := measurable_Ex adm_sphere.cont hgU.meas
  have hFm : AEStronglyMeasurable (fun x ↦ ∫ v, ch ⟪v, x⟫ * h v ∂μ) volume := by
    simp only [hform]
    have h1 : Measurable fun x : AmbientSpace ↦ ch ((U.symm x) 2) :=
      continuous_ch.measurable.comp (Continuous.measurable (by fun_prop))
    exact (h1.mul (hEm.comp hTm)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hγ0) ENNReal.ofReal_ne_top hFm,
    ENNReal.toReal_ofReal hγ0.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  calc _ = ∫⁻ x, ‖Ex sφ g (T x)‖ₑ ^ γ := by
        refine lintegral_congr fun x ↦ ?_
        rw [hform, eNorm_mul, ← ofReal_norm (ch _), norm_ch, ENNReal.ofReal_one, one_mul]
    _ = ∫⁻ y, ‖Ex sφ g y‖ₑ ^ γ ∂(Measure.map T volume) :=
        (lintegral_map (hEm.eNorm.pow_const γ) hTm).symm
    _ = c * ∫⁻ y, ‖Ex sφ g y‖ₑ ^ γ := by rw [hcT, lintegral_smul_measure, ENNReal.smul_def,
        smul_eq_mul]
    _ ≤ c * W := by gcongr; exact hglob adm_sphere hgU

/-- The extension operator of the sphere maps bounded functions to `L^γ`. -/
private theorem ok_surface {γ : ℝ} (hγ : 10 / 3 < γ) (hγ4 : γ ≤ 4) : Ok γ surfaceMeasure := by
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_sphere (0 : AmbientSpace) 1) (e := 1 / 300) (by norm_num)
  have key : ∀ t : Set AmbientSpace, t.Finite → t ⊆ unitSphere →
      Ok γ (surfaceMeasure.restrict (⋃ x ∈ t, Metric.ball x (1 / 300))) := by
    intro t ht
    induction t, ht using Set.Finite.induction_on with
    | empty =>
      intro _
      have h0 : surfaceMeasure.restrict (⋃ x ∈ (∅ : Set AmbientSpace), Metric.ball x (1 / 300)) =
          0 := by simp
      rw [h0]
      exact ⟨inferInstance, 0, by simp, fun h _ _ ↦ by simp⟩
    | @insert a s ha hs ih =>
      intro hsub
      have hm : MeasurableSet (⋃ x ∈ s, Metric.ball x (1 / 300 : ℝ)) :=
        (isOpen_biUnion fun x _ ↦ Metric.isOpen_ball).measurableSet
      have h1 : ⋃ x ∈ insert a s, Metric.ball x (1 / 300 : ℝ) =
          (⋃ x ∈ s, Metric.ball x (1 / 300 : ℝ)) ∪
            (Metric.ball a (1 / 300) \ ⋃ x ∈ s, Metric.ball x (1 / 300 : ℝ)) := by
        rw [union_sdiff_self, biUnion_insert, union_comm]
      rw [h1, Measure.restrict_union disjoint_sdiff_right (measurableSet_ball.diff hm)]
      exact (ih ((subset_insert _ _).trans hsub)).add (by linarith)
        (ok_piece hγ hγ4 (hsub (mem_insert _ _)) (measurableSet_ball.diff hm) sdiff_subset)
  have hcov' : unitSphere ⊆ ⋃ x ∈ t, Metric.ball x (1 / 300) := hcov
  have h := key t htf hts
  have h2 : surfaceMeasure.restrict (⋃ x ∈ t, Metric.ball x (1 / 300)) = surfaceMeasure := by
    rw [surfaceMeasure, Measure.restrict_restrict
      (isOpen_biUnion fun x _ ↦ Metric.isOpen_ball).measurableSet, inter_eq_right.2 hcov']
  rwa [h2] at h

/-- The extension estimate for the sphere at every exponent in `(10 / 3, 4]`. -/
private theorem extensionEstimate_of_gt {γ : ℝ} (hγ : 10 / 3 < γ) (hγ4 : γ ≤ 4) :
    ExtensionEstimate (ENNReal.ofReal γ) := by
  obtain ⟨hfin, C, hC, hE⟩ := ok_surface hγ hγ4
  obtain ⟨_, _, hinf⟩ := upperBoundInfinity_holds
  refine ⟨C, hC.lt_top, fun f hf ↦ ⟨(hinf f hf).1, ?_⟩⟩
  set M := lpNorm f ⊤ surfaceMeasure with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hMe : eLpNorm f ⊤ surfaceMeasure = ENNReal.ofReal M := (ofReal_lpNorm hf).symm
  -- a bounded measurable representative
  set f₁ := hf.aestronglyMeasurable.mk f with hf₁
  have hf₁m : Measurable f₁ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfe : f =ᵐ[surfaceMeasure] f₁ := hf.aestronglyMeasurable.ae_eq_mk
  set S := {v | ‖f₁ v‖ ≤ M} with hS
  have hSm : MeasurableSet S := measurableSet_le hf₁m.norm measurable_const
  set h : AmbientSpace → ℂ := fun v ↦ (M : ℂ)⁻¹ * S.indicator f₁ v with hh
  have hSb (v : AmbientSpace) : ‖S.indicator f₁ v‖ ≤ M := by
    by_cases hv : v ∈ S
    · rw [indicator_of_mem hv]; exact hv
    · rw [indicator_of_notMem hv, norm_zero]; exact hM0
  have hhm : Measurable h := (hf₁m.indicator hSm).const_mul _
  have hh1 (v : AmbientSpace) : ‖h v‖ ≤ 1 := by
    simp only [hh]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM0]
    calc _ ≤ M⁻¹ * M := by gcongr; exact hSb v
      _ ≤ 1 := inv_mul_le_one
  have hhe : ∀ᵐ v ∂surfaceMeasure, f v = M * h v := by
    filter_upwards [hfe, ae_le_lpNorm_exponent_top hf] with v h1 h2
    have h3 : v ∈ S := by change ‖f₁ v‖ ≤ M; rw [← h1]; exact h2
    simp only [hh]
    rw [indicator_of_mem h3, h1]
    rcases hM0.eq_or_lt with h0 | h0
    · have h4 : f₁ v = 0 := by
        have : ‖f₁ v‖ ≤ M := h3
        rw [← h0] at this
        exact norm_le_zero_iff.1 this
      rw [h4]; simp
    · rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast h0.ne'), one_mul]
  have hext : extension f = (M : ℂ) • fun x ↦ ∫ v, ch ⟪v, x⟫ * h v ∂surfaceMeasure := by
    ext x
    rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hhe] with v hv
    rw [hv, Circle.smul_def, smul_eq_mul]
    change ch ⟪v, x⟫ * (M * h v) = _
    ring
  rw [hext, eLpNorm_const_smul, hMe, mul_comm, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg hM0]
  gcongr
  exact hE h hhm hh1

/-- Tao and Bourgain--Guth's row: `C₄₆ ≤ 10/3`. -/
def upperBoundTenThirds : Prop :=
  restrictionExponent ≤ (10 : ENNReal) / 3

/--
The statement that Tao and Bourgain--Guth's row holds: `C₄₆ ≤ 10/3`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `10/3`: T. Tao, A sharp bilinear restriction estimate for paraboloids, Geom. Funct.
Anal. 13 (2003), no. 6, 1359–1384; J. Bourgain and L. Guth, Bounds on oscillatory integral operators
based on multilinear estimates, Geom. Funct. Anal. 21 (2011), no. 6, 1239–1295.
-/
public theorem upperBoundTenThirds_holds : upperBoundTenThirds := by
  have h103 : (10 : ℝ≥0∞) / 3 = ENNReal.ofReal (10 / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  refine le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_
  rw [h103] at ha
  obtain ⟨b, hb1, hb2⟩ := exists_between ha
  have hbt : b ≠ ⊤ := ne_top_of_lt hb2
  have hbr : 10 / 3 < b.toReal := (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) hbt).1 hb1
  set γ := min b.toReal 4 with hγ
  have h1 : 10 / 3 < γ := lt_min hbr (by norm_num)
  have h2 : γ ≤ 4 := min_le_right _ _
  have h3 : FiniteAdmissibleExponent (ENNReal.ofReal γ) := by
    refine ⟨ENNReal.ofReal_ne_top, ?_, extensionEstimate_of_gt h1 h2⟩
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (sInf_le h3).trans ?_
  calc ENNReal.ofReal γ ≤ ENNReal.ofReal b.toReal := ENNReal.ofReal_le_ofReal (min_le_left _ _)
    _ = b := ENNReal.ofReal_toReal hbt
    _ ≤ a := hb2.le

end MathlibExt.Analysis.SphereRestrictionExponentWanted
