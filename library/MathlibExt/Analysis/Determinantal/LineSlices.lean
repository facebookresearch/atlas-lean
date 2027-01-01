/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
import MathlibExt.Analysis.SineIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Line slices of the determinantal form

For complex Schwartz functions on the plane, the truncated form converges to the alternating sum
of six sector integrals as the cutoff tends to zero from above. In each ordered sector the first
coordinates `s, t` have the same sign and `0 < |s| < |t|`, so `δ = s / t` lies in `(0, 1)`. For
positive slope and cutoff, the Fourier multiplier of the symmetrically truncated line integral
has norm at most 16.
-/

open MeasureTheory Filter Set
open scoped FourierTransform SchwartzMap Topology Real

noncomputable section

namespace MathlibExt.Analysis.DeterminantalTrilinearFormBoundAIMAnalysisProblem65Wanted

@[expose] public section

/-- The determinant `det[1 1 1; x y z]` of the `3 × 3` matrix whose first row is `(1, 1, 1)` and
whose columns below it are `x, y, z ∈ ℝ²` (the kernel of Gressman et al.). -/
noncomputable def det3 (x y z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Matrix.det !![1, 1, 1; x 0, y 0, z 0; x 1, y 1, z 1]

/-- The truncated form of Gressman et al. with `δ(x + y + z)` integrated out by `z = -x - y`:
`∫∫_{|det[1 1 1; x y z]| > ε} f(x) g(y) h(z) / det[1 1 1; x y z] dx dy`. -/
noncomputable def truncatedDeterminantalForm
    (f g h : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ) (ε : ℝ) : ℂ :=
  ∫ w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
    Set.indicator {w | ε < |det3 w.1 w.2 (-(w.1 + w.2))|}
      (fun w => f w.1 * g w.2 * h (-(w.1 + w.2)) / (det3 w.1 w.2 (-(w.1 + w.2)) : ℂ)) w

end

end MathlibExt.Analysis.DeterminantalTrilinearFormBoundAIMAnalysisProblem65Wanted

namespace MathlibExt.Analysis.Determinantal

open DeterminantalTrilinearFormBoundAIMAnalysisProblem65Wanted

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The product of the Fourier transforms of three Schwartz functions on `ℝ`, evaluated at
frequencies `w.1`, `w.2` and `-(w.1 + w.2)`. -/
@[expose] public def spectrum (A B C : 𝓢(ℝ, ℂ)) (w : ℝ × ℝ) : ℂ :=
  𝓕 A w.1 * 𝓕 B w.2 * 𝓕 C (-(w.1 + w.2))

/-- The integral of `spectrum A B C` against the sign of `δ * w.2 - w.1` for three Schwartz
functions on `ℝ` and a real slope `δ`. -/
@[expose] public def signForm (δ : ℝ) (A B C : 𝓢(ℝ, ℂ)) : ℂ :=
  ∫ w : ℝ × ℝ, spectrum A B C w * Real.sign (δ * w.2 - w.1)

/-- For complex Schwartz functions `A, B, C` on `ℝ`, the product of their Fourier transforms at
`ξ`, `η` and `-(ξ + η)` is integrable in `(ξ, η)` over `ℝ²`. -/
public theorem integrable_spectrum (A B C : 𝓢(ℝ, ℂ)) : Integrable (spectrum A B C) := by
  refine ((𝓕 A).integrable.mul_prod (𝓕 B).integrable).mul_bdd
    (g := fun w : ℝ × ℝ => 𝓕 C (-(w.1 + w.2)))
    (c := SchwartzMap.seminorm ℝ 0 0 (𝓕 C)) ?_ ?_
  · exact ((𝓕 C).continuous.comp (continuous_fst.add continuous_snd).neg).aestronglyMeasurable
  · exact Eventually.of_forall fun w => (𝓕 C).norm_le_seminorm ℝ _

private def tone (x : ℝ) : ℂ := Complex.exp ((2 * π * x : ℝ) * Complex.I)

private theorem tone_add (x y : ℝ) : tone (x + y) = tone x * tone y := by
  unfold tone
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem norm_tone (x : ℝ) : ‖tone x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem inverse (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (∫ k : ℝ, tone (x * k) * 𝓕 f k) = f x := by
  have hi : 𝓕⁻ (𝓕 f : 𝓢(ℝ, ℂ)) = f := FourierTransform.fourierInv_fourier_eq f
  have he := congrArg (fun g : 𝓢(ℝ, ℂ) => g x) hi
  simpa only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', RCLike.inner_apply, conj_trivial,
    smul_eq_mul, tone] using he

/-- For complex Schwartz functions `A, B, C` on `ℝ` and real shifts `a, b`, the integral of
`A (u + a) * B (u + b) * C u` equals the integral of `spectrum A B C` against the phase
`exp(2πi(aξ + bη))` over the frequency plane. -/
public theorem integral_translate_triple (A B C : 𝓢(ℝ, ℂ)) (a b : ℝ) :
    (∫ u, A (u + a) * B (u + b) * C u) =
      ∫ w : ℝ × ℝ, spectrum A B C w *
        Complex.exp ((2 * π * (a * w.1 + b * w.2) : ℝ) * Complex.I) := by
  let f (u : ℝ) (w : ℝ × ℝ) :=
    (tone ((u + a) * w.1) * 𝓕 A w.1) * (tone ((u + b) * w.2) * 𝓕 B w.2) * C u
  have hc : Continuous tone := by unfold tone; fun_prop
  have hi : Integrable (Function.uncurry f) (volume.prod volume) := by
    have h₁ : Integrable (fun w : ℝ × ℝ => 𝓕 A w.1 * 𝓕 B w.2) :=
      (𝓕 A).integrable.mul_prod (𝓕 B).integrable
    refine ((C.integrable (μ := volume)).mul_prod h₁).norm.mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold Function.uncurry f; fun_prop
    · exact Eventually.of_forall fun w => by
        simp only [Function.uncurry, f, norm_mul, norm_tone, one_mul]; exact le_of_eq (by ring)
  have hleft (u : ℝ) : A (u + a) * B (u + b) * C u = ∫ w, f u w := by
    unfold f
    rw [integral_mul_const, Measure.volume_eq_prod,
      integral_prod_mul (fun k => tone ((u + a) * k) * 𝓕 A k)
      (fun l => tone ((u + b) * l) * 𝓕 B l), inverse, inverse]
  simp_rw [hleft]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  have hg : 𝓕 C (-(w.1 + w.2)) = ∫ u, tone (u * (w.1 + w.2)) * C u := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, tone]
    ring_nf
  dsimp only [spectrum]
  rw [hg, ← integral_const_mul, ← integral_mul_const]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  change f u w = _ * tone (a * w.1 + b * w.2)
  unfold f
  rw [add_mul, add_mul, mul_add, tone_add, tone_add, tone_add, tone_add]
  ring

private def lineForm (δ a : ℝ) (A B C : 𝓢(ℝ, ℂ)) : ℂ :=
  ∫ v : ℝ, {v : ℝ | a < |v|}.indicator
    (fun v => (∫ u, A u * B (u + v) * C (u + v / (1 + δ))) / (v : ℂ)) v

private def band (a R b : ℝ) : ℂ :=
  ∫ v in {v : ℝ | a < |v| ∧ |v| < R}, Complex.exp ((2 * π * b * v : ℝ) * Complex.I) / v

private theorem band_eq {a R : ℝ} (ha : 0 < a) (hR : a < R) (b : ℝ) :
    band a R b = 2 * Complex.I * (SineIntegral.sineIntegral (2 * π * b * R) -
      SineIntegral.sineIntegral (2 * π * b * a) : ℝ) := by
  let s := 2 * π * b
  let f (v : ℝ) := Complex.exp ((s * v : ℝ) * Complex.I) / v
  have hc : ContinuousOn f (Icc a R) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    exact fun v hv => Complex.ofReal_ne_zero.mpr (ha.trans_le hv.1).ne'
  have hd : ContinuousOn f (Icc (-R) (-a)) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    exact fun v hv => Complex.ofReal_ne_zero.mpr (hv.2.trans_lt (neg_neg_of_pos ha)).ne
  have hu : {v : ℝ | a < |v| ∧ |v| < R} = Ioo a R ∪ Ioo (-R) (-a) := by
    ext v; simp only [mem_ofPred_eq, lt_abs, abs_lt, mem_union, mem_Ioo]; grind
  have hdis : Disjoint (Ioo a R) (Ioo (-R) (-a)) :=
    Set.disjoint_left.mpr fun x hx hx' => by linarith [hx.1, hx'.2]
  have hpos : IntervalIntegrable f volume a R := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hR.le]
  have hneg : IntervalIntegrable (fun v => f (-v)) volume a R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hR.le]
    exact hd.comp continuous_neg.continuousOn (fun _ hv => ⟨neg_le_neg hv.2, neg_le_neg hv.1⟩)
  let g (v : ℝ) := s * Real.sinc (v * s)
  have hg : Continuous g := continuous_const.mul (Real.continuous_sinc.comp
    (continuous_id.mul continuous_const))
  have hint : ∫ v in a..R, g v = SineIntegral.sineIntegral (s * R) -
      SineIntegral.sineIntegral (s * a) := by
    rw [← SineIntegral.integral_mul_sinc, ← SineIntegral.integral_mul_sinc]
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 a) (hg.intervalIntegrable a R))
  unfold band
  rw [hu, setIntegral_union hdis measurableSet_Ioo
    (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (hd.integrableOn_Icc.mono_set Ioo_subset_Icc_self), ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    ← intervalIntegral.integral_of_le (neg_le_neg hR.le), ← intervalIntegral.integral_comp_neg f,
    ← intervalIntegral.integral_add hpos hneg, ← hint, ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le hR.le] at hv
  have hv₀ := ha.trans_le hv.1
  have he : g v = Real.sin (s * v) / v := by
    by_cases hs : s = 0
    · simp [g, hs]
    unfold g
    rw [Real.sinc_of_ne_zero (mul_ne_zero hv₀.ne' hs), mul_comm v s]
    field_simp
  simp only [f, he, mul_neg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg, Complex.ofReal_div]
  ring

private def sliceProduct (δ : ℝ) (A B C : 𝓢(ℝ, ℂ)) (v : ℝ) :=
  ∫ u, A u * B (u + v) * C (u + v / (1 + δ))

private def slopeFreq (δ : ℝ) (w : ℝ × ℝ) := (δ * w.2 - w.1) / (1 + δ)

private theorem sliceProduct_eq {δ : ℝ} (hδ : 0 < δ) (A B C : 𝓢(ℝ, ℂ)) (v : ℝ) :
    sliceProduct δ A B C v = ∫ w, spectrum A B C w * tone (slopeFreq δ w * v) := by
  let t := v / (1 + δ)
  have he := integral_translate_triple A B C (-t) (v - t)
  change (∫ u, A u * B (u + v) * C (u + t)) = _
  rw [← integral_sub_right_eq_self (fun u => A u * B (u + v) * C (u + t)) t]
  have hh (u : ℝ) : u - t + v = u + (v - t) := by ring
  simp_rw [sub_add_cancel, hh]
  conv_lhs => enter [2, u, 1, 1]; rw [sub_eq_add_neg]
  rw [he]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only [tone, slopeFreq]
  rw [show -t * w.1 + (v - t) * w.2 = (δ * w.2 - w.1) / (1 + δ) * v by
    unfold t; field_simp; ring]

private theorem sliceProduct_integrable (δ : ℝ) (A B C : 𝓢(ℝ, ℂ)) :
    Integrable (sliceProduct δ A B C) := by
  have h₁ := (measurePreserving_prod_add (volume : Measure ℝ) volume).integrable_comp_of_integrable
    (A.integrable.mul_prod B.integrable)
  have h₂ := h₁.mul_bdd (g := fun p : ℝ × ℝ => C (p.1 + p.2 / (1 + δ)))
    (c := SchwartzMap.seminorm ℝ 0 0 C) (by fun_prop)
    (Eventually.of_forall fun _ => C.norm_le_seminorm ℝ _)
  exact h₂.integral_prod_right

private def ann (a R : ℝ) := {v : ℝ | a < |v| ∧ |v| < R}

private theorem measurable_ann (a R : ℝ) : MeasurableSet (ann a R) :=
  (measurableSet_lt measurable_const continuous_abs.measurable).inter
    (measurableSet_lt continuous_abs.measurable measurable_const)

private theorem finite_slice {δ a R : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hR : a < R)
    (A B C : 𝓢(ℝ, ℂ)) :
    (∫ v in ann a R, sliceProduct δ A B C v / (v : ℂ)) =
      ∫ w, spectrum A B C w * (2 * Complex.I *
        (SineIntegral.sineIntegral (2 * π * slopeFreq δ w * R) -
          SineIntegral.sineIntegral (2 * π * slopeFreq δ w * a) : ℝ)) := by
  let E := ann a R
  let f (v : ℝ) (w : ℝ × ℝ) := spectrum A B C w * (tone (slopeFreq δ w * v) / (v : ℂ))
  have he : volume E ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
    (measure_mono (show E ⊆ Ioo (-R) R from fun _ hv => abs_lt.mp hv.2)) measure_Ioo_lt_top)
  have hconst : Integrable (fun _ : ℝ => a⁻¹) (volume.restrict E) := integrableOn_const he
  have hi : Integrable (Function.uncurry f) ((volume.restrict E).prod volume) := by
    refine (hconst.mul_prod (integrable_spectrum A B C).norm).mono' ?_ ?_
    · have h₁ := (𝓕 A).continuous
      have h₂ := (𝓕 B).continuous
      have h₃ := (𝓕 C).continuous
      unfold Function.uncurry f spectrum tone slopeFreq
      apply Measurable.aestronglyMeasurable; fun_prop
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurable_ann a R))]
        with p hp
      simp only [Function.uncurry, f, norm_mul, norm_div, norm_tone, Complex.norm_real,
        Real.norm_eq_abs, one_div]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (ha.trans hp.1) ha).mpr hp.1.le)
        (norm_nonneg _)
  calc
    _ = ∫ v in E, ∫ w, f v w := by
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [sliceProduct_eq hδ, f, ← mul_div_assoc, integral_div]
    _ = ∫ w, ∫ v in E, f v w := integral_integral_swap hi
    _ = _ := by
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only [f, tone]
      simp_rw [← mul_assoc (2 * π) (slopeFreq δ w)]
      rw [integral_const_mul, ← band_eq ha hR]
      rfl

private theorem lineForm_eq {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) (A B C : 𝓢(ℝ, ℂ)) :
    lineForm δ a A B C = ∫ w : ℝ × ℝ, spectrum A B C w *
      (Complex.I * (π * Real.sign (δ * w.2 - w.1) -
        2 * SineIntegral.sineIntegral (2 * π * ((δ * w.2 - w.1) / (1 + δ)) * a) : ℝ)) := by
  let U := {v : ℝ | a < |v|}
  have hm : MeasurableSet U := measurableSet_lt measurable_const continuous_abs.measurable
  let F := fun v : ℝ => sliceProduct δ A B C v / (v : ℂ)
  have hi : IntegrableOn F U := by
    simp only [F, div_eq_mul_inv]
    apply Integrable.mul_bdd (c := a⁻¹) (sliceProduct_integrable δ A B C).integrableOn
      (by fun_prop)
    filter_upwards [ae_restrict_mem hm] with v hv
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
    exact (inv_le_inv₀ (ha.trans hv) ha).mpr hv.le
  have he : (⋃ R : ℝ, ann a R) = U := by
    ext v
    exact mem_iUnion.trans ⟨fun ⟨_, hv⟩ => hv.1, fun hv => ⟨|v| + 1, hv, lt_add_one _⟩⟩
  have ht : Tendsto (fun R : ℝ => ∫ v in ann a R, F v) atTop (𝓝 (lineForm δ a A B C)) := by
    have he' : lineForm δ a A B C = ∫ v in U, F v := integral_indicator hm
    rw [he', ← he]
    exact tendsto_setIntegral_of_monotone (measurable_ann a)
      (fun _ _ h _ hv => ⟨hv.1, hv.2.trans_le h⟩) (by rwa [he])
  let s (w) := 2 * π * slopeFreq δ w
  let G (R : ℝ) (w : ℝ × ℝ) := spectrum A B C w * (2 * Complex.I *
    (SineIntegral.sineIntegral (s w * R) - SineIntegral.sineIntegral (s w * a) : ℝ))
  have ht' : Tendsto (fun R => ∫ w, G R w) atTop (𝓝 (lineForm δ a A B C)) := by
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop a] with R hR using finite_slice hδ ha hR A B C
  apply tendsto_nhds_unique ht'
  refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖spectrum A B C w‖ * 16)
    (Eventually.of_forall fun R => ?_) (Eventually.of_forall fun R => Eventually.of_forall
      fun w => ?_) ((integrable_spectrum A B C).norm.mul_const _) (Eventually.of_forall ?_)
  · have hc := SineIntegral.continuous_sineIntegral
    have h₁ := (𝓕 A).continuous
    have h₂ := (𝓕 B).continuous
    have h₃ := (𝓕 C).continuous
    unfold G spectrum s slopeFreq
    fun_prop
  · simp only [G, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    linarith [abs_sub (SineIntegral.sineIntegral (s w * R)) (SineIntegral.sineIntegral (s w * a)),
      SineIntegral.abs_sineIntegral_le (s w * R), SineIntegral.abs_sineIntegral_le (s w * a)]
  intro w
  have heq : Real.sign (s w) = Real.sign (δ * w.2 - w.1) := by
    rcases lt_trichotomy (δ * w.2 - w.1) 0 with h | h | h
    · rw [Real.sign_of_neg h, Real.sign_of_neg]
      exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos h (by positivity))
    · simp [s, slopeFreq, h]
    · rw [Real.sign_of_pos h, Real.sign_of_pos]; unfold s slopeFreq; positivity
  have hlim := (Complex.continuous_ofReal.tendsto _).comp
    ((SineIntegral.tendsto_sineIntegral_mul_atTop (s w)).sub_const
      (SineIntegral.sineIntegral (s w * a)))
  have hl := (hlim.const_mul (2 * Complex.I)).const_mul (spectrum A B C w)
  rw [heq] at hl
  convert! hl using 2
  congr 1
  unfold s slopeFreq
  push_cast
  ring

private def multiplier (δ a : ℝ) (w : ℝ × ℝ) :=
  Complex.I * (π * Real.sign (δ * w.2 - w.1) -
    2 * SineIntegral.sineIntegral (2 * π * slopeFreq δ w * a) : ℝ)

private theorem multiplier_bound (δ a : ℝ) (w : ℝ × ℝ) : ‖multiplier δ a w‖ ≤ 16 := by
  have hs : |Real.sign (δ * w.2 - w.1)| ≤ 1 := by
    rcases Real.sign_apply_eq (δ * w.2 - w.1) with h | h | h <;> simp [h]
  rw [multiplier, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [mul_le_of_le_one_right Real.pi_pos.le hs, Real.pi_lt_four,
    SineIntegral.abs_sineIntegral_le (2 * π * slopeFreq δ w * a)]

private theorem measurable_multiplier (δ a : ℝ) : Measurable (multiplier δ a) := by
  have hs : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hc := SineIntegral.continuous_sineIntegral.measurable
  unfold multiplier slopeFreq; fun_prop

private theorem tendsto_lineForm {δ : ℝ} (hδ : 0 < δ) (A B C : 𝓢(ℝ, ℂ)) :
    Tendsto (fun a => lineForm δ a A B C) (𝓝[>] 0) (𝓝 (Complex.I * π * signForm δ A B C)) := by
  let S := spectrum A B C
  have hi := integrable_spectrum A B C
  have hlim : Tendsto (fun a => ∫ w, S w * multiplier δ a w) (𝓝[>] 0)
      (𝓝 (∫ w : ℝ × ℝ, Complex.I * π * (S w * Real.sign (δ * w.2 - w.1)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖S w‖ * 16)
      (Eventually.of_forall fun a => hi.aestronglyMeasurable.mul
        (measurable_multiplier δ a).aestronglyMeasurable) (Eventually.of_forall fun a =>
          Eventually.of_forall fun w => ?_) (hi.norm.mul_const _) (Eventually.of_forall fun w => ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (multiplier_bound _ _ _) (norm_nonneg _)
    · have hc := SineIntegral.continuous_sineIntegral
      have ht : Continuous (fun a => S w * multiplier δ a w) := by
        unfold multiplier; fun_prop
      have he := ht.continuousWithinAt (x := 0) (s := Ioi 0)
      have hv : S w * multiplier δ 0 w = Complex.I * π * (S w * Real.sign (δ * w.2 - w.1)) := by
        simp [multiplier, SineIntegral.sineIntegral_zero]; ring
      rw [← hv]
      exact he
  rw [integral_const_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha using (lineForm_eq hδ ha A B C).symm

private theorem exists_slice (f : 𝓢(Plane, ℂ)) (s : ℝ) :
    ∃ A : 𝓢(ℝ, ℂ), s ≠ 0 → ∀ u : ℝ, A u = f !₂[s, s * u] := by
  by_cases hs : s = 0
  · exact ⟨0, fun h => (h hs).elim⟩
  let g : ℝ → Plane := fun u => !₂[s, 0] + u • !₂[0, s]
  have hg : g.HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).add
      (Function.HasTemperateGrowth.id'.smul (Function.HasTemperateGrowth.const _))
  let L := (s⁻¹) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)
  have hL : Function.LeftInverse L g := by
    intro u
    simp [L, g, mul_comm u, hs]
  refine ⟨SchwartzMap.compCLMOfAntilipschitz ℝ hg (L.lipschitzWith.to_rightInverse hL) f, ?_⟩
  intro _ u
  change f (g u) = _
  congr 1
  ext i
  fin_cases i <;> simp [g, mul_comm]

/-- A Schwartz function on the line chosen so that for `s ≠ 0` it restricts the planar Schwartz
function `f` to the vertical line through `(s, 0)`, parametrized by slope. The choice at `s = 0`
is unspecified. -/
public def slopeSlice (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (s : ℝ) : 𝓢(ℝ, ℂ) :=
  (exists_slice f s).choose

/-- For a complex Schwartz function `f` on the plane and `s ≠ 0`, the slice at slope `u` is the
value of `f` at `(s, s * u)`. -/
public theorem slopeSlice_apply (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) {s : ℝ} (hs : s ≠ 0)
    (u : ℝ) : slopeSlice f s u = f !₂[s, s * u] := by
  exact (exists_slice f s).choose_spec hs u

private theorem vertical_decay (f : 𝓢(Plane, ℂ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s y : ℝ, ‖f !₂[s, y]‖ ≤ K / (1 + |s|) ^ 2 * (1 + y ^ 2)⁻¹ := by
  let C := SchwartzMap.seminorm ℝ 0 0 f
  let D := SchwartzMap.seminorm ℝ 4 0 f
  have hc : 0 ≤ C := apply_nonneg _ _
  have hd : 0 ≤ D := apply_nonneg _ _
  refine ⟨4 * (C + D), by positivity, fun s y => ?_⟩
  let v : Plane := !₂[s, y]
  have hs : |s| ≤ ‖v‖ := by simpa [v] using PiLp.norm_apply_le v 0
  have hy : |y| ≤ ‖v‖ := by simpa [v] using PiLp.norm_apply_le v 1
  have h₁ : (1 + |s|) ^ 2 ≤ 2 * (1 + ‖v‖ ^ 2) := by
    nlinarith [sq_nonneg (1 - |s|), pow_le_pow_left₀ (abs_nonneg _) hs 2]
  have h₂ : 1 + y ^ 2 ≤ 1 + ‖v‖ ^ 2 := by
    nlinarith [sq_le_sq.mpr (hy.trans (le_abs_self _))]
  have h₃ : (1 + |s|) ^ 2 * (1 + y ^ 2) ≤ 4 * (1 + ‖v‖ ^ 4) := by
    refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans ?_
    nlinarith [sq_nonneg (1 - ‖v‖ ^ 2)]
  rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left h₃ (norm_nonneg (f v))).trans
  unfold C D
  linarith [f.norm_le_seminorm ℝ v, f.norm_pow_mul_le_seminorm ℝ 4 v]

private theorem slice_sup (f : 𝓢(Plane, ℂ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, s ≠ 0 → ∀ k,
      ‖𝓕 (slopeSlice f s) k‖ ≤ K / (|s| * (1 + |s|) ^ 2) := by
  obtain ⟨K, hK, hf⟩ := vertical_decay f
  refine ⟨K * π, by positivity, fun s hs k => ?_⟩
  rw [SchwartzMap.fourier_coe]
  apply (Real.norm_fourier_le_integral_norm _ _).trans
  apply le_trans (integral_mono (slopeSlice f s).integrable.norm
    ((integrable_inv_one_add_sq.comp_mul_left' hs).const_mul (K / (1 + |s|) ^ 2)) ?_)
  · rw [integral_const_mul, Measure.integral_comp_mul_left (fun y : ℝ => (1 + y ^ 2)⁻¹),
      integral_univ_inv_one_add_sq, smul_eq_mul, abs_inv]
    exact le_of_eq (by rw [div_mul_eq_div_div]; ring)
  intro x
  simp only [slopeSlice_apply _ hs]
  exact hf s (s * x)

open LineDeriv

private def vertical (f : 𝓢(Plane, ℂ)) : 𝓢(Plane, ℂ) := ∂_{(!₂[0, 1] : Plane)} f

private theorem vertical_slice (f : 𝓢(Plane, ℂ)) {s : ℝ} (hs : s ≠ 0) :
    slopeSlice (vertical f) s = ∂_{s⁻¹} (slopeSlice f s) := by
  ext u
  rw [slopeSlice_apply _ hs, vertical, SchwartzMap.lineDerivOp_apply, SchwartzMap.lineDerivOp_apply]
  unfold lineDeriv
  congr 1
  funext t
  rw [slopeSlice_apply _ hs]
  congr 1
  ext i
  fin_cases i <;> simp [mul_add, ← mul_assoc]
  field_simp

private theorem vertical_bound (f : 𝓢(Plane, ℂ)) {s : ℝ} (hs : s ≠ 0) (k : ℝ) :
    |k / s| * ‖𝓕 (slopeSlice f s) k‖ ≤ ‖𝓕 (slopeSlice (vertical f) s) k‖ := by
  have ht : Function.HasTemperateGrowth (inner ℝ · s⁻¹) :=
    ((innerSL ℝ).flip s⁻¹).hasTemperateGrowth
  rw [vertical_slice f hs, SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply ht, norm_smul, norm_smul, RCLike.inner_apply, conj_trivial,
    Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_comm s⁻¹, ← div_eq_mul_inv]
  exact le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])

private theorem slice_fourier_bounds (f : 𝓢(Plane, ℂ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, s ≠ 0 → (∫ k, ‖𝓕 (slopeSlice f s) k‖) ≤ K ∧
      ∀ k, ‖𝓕 (slopeSlice f s) k‖ ≤ K / (|s| * (1 + |s|) ^ 2) := by
  obtain ⟨A, hA, ha⟩ := slice_sup f
  obtain ⟨B, hB, hb⟩ := slice_sup (vertical (vertical f))
  refine ⟨max A ((A + B) * π), le_max_of_le_left hA, fun s hs => ⟨?_, fun k =>
    (ha s hs k).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))⟩⟩
  have h₀ := abs_pos.mpr hs
  have hden : |s| ≤ |s| * (1 + |s|) ^ 2 := le_mul_of_one_le_right h₀.le (one_le_pow₀ (by simp))
  have he (k : ℝ) : ‖𝓕 (slopeSlice f s) k‖ ≤ (A + B) / |s| * (1 + (k / s) ^ 2)⁻¹ := by
    have h₁ := (mul_le_mul_of_nonneg_left (vertical_bound f hs k) (abs_nonneg _)).trans
      ((vertical_bound (vertical f) hs k).trans (hb s hs k))
    rw [← mul_assoc, ← sq, sq_abs] at h₁
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), add_div, mul_comm, add_mul, one_mul]
    exact add_le_add ((ha s hs k).trans (div_le_div_of_nonneg_left hA h₀ hden))
      (h₁.trans (div_le_div_of_nonneg_left hB h₀ hden))
  apply (integral_mono (𝓕 (slopeSlice f s)).integrable.norm
    ((integrable_inv_one_add_sq.comp_div hs).const_mul _) he).trans
  rw [integral_const_mul, Measure.integral_comp_div (fun y : ℝ => (1 + y ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ h₀.ne']
  exact le_max_right _ _

private def sliceTerm (f g h : 𝓢(Plane, ℂ)) (ε δ t : ℝ) : ℂ :=
  (|t| / 3 : ℝ) * lineForm δ (ε / (3 * |δ * t * t|))
    (slopeSlice f (δ * t)) (slopeSlice g t) (slopeSlice h (-(1 + δ) * t))

private theorem lineForm_bound {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) (A B C : 𝓢(ℝ, ℂ))
    {K : ℝ} (hB : ∀ k, ‖𝓕 B k‖ ≤ K) :
    ‖lineForm δ a A B C‖ ≤ 16 * K * ((∫ k, ‖𝓕 A k‖) * ∫ k, ‖𝓕 C k‖) := by
  let g (w : ℝ × ℝ) := ‖𝓕 A w.1‖ * ‖𝓕 C (-(w.1 + w.2))‖
  have h₁ : Integrable (fun y : ℝ => ‖𝓕 C (-y)‖) := by
    have hneg := (integrable_comp_mul_left_iff (fun y : ℝ => ‖𝓕 C y‖)
      (by norm_num : (-1 : ℝ) ≠ 0)).mpr (𝓕 C).integrable.norm
    simpa only [neg_one_mul] using hneg
  have h₂ := (measurePreserving_prod_add (volume : Measure ℝ) volume).integrable_comp_of_integrable
    ((𝓕 A).integrable.norm.mul_prod h₁)
  have hi : Integrable g := h₂
  have hg : (∫ w, g w) = (∫ k, ‖𝓕 A k‖) * ∫ k, ‖𝓕 C k‖ := by
    rw [Measure.volume_eq_prod, integral_prod g hi]
    unfold g
    simp_rw [integral_const_mul, integral_add_left_eq_self (fun y : ℝ => ‖𝓕 C (-y)‖),
      integral_neg_eq_self (fun y : ℝ => ‖𝓕 C y‖) volume, integral_mul_const]
  rw [lineForm_eq hδ ha, ← hg, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  refine Eventually.of_forall fun w => ?_
  change ‖spectrum A B C w * multiplier δ a w‖ ≤ _
  rw [norm_mul, spectrum, norm_mul, norm_mul]
  have hK := (norm_nonneg _).trans (hB w.2)
  apply (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hB w.2) (norm_nonneg _)) (norm_nonneg _))
    (multiplier_bound δ a w) (norm_nonneg _) (by positivity)).trans
  unfold g
  exact le_of_eq (by ring)

private theorem sliceTerm_bound (f g h : 𝓢(Plane, ℂ)) :
    ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, t ≠ 0 →
      ‖sliceTerm f g h ε δ t‖ ≤ K / (1 + |t|) ^ 2 := by
  obtain ⟨A, hA, ha⟩ := slice_fourier_bounds f
  obtain ⟨B, hB, hb⟩ := slice_fourier_bounds g
  obtain ⟨C, hC, hc⟩ := slice_fourier_bounds h
  refine ⟨16 * B * (A * C) / 3, fun ε hε δ hδ t ht => ?_⟩
  have hd := hδ.1
  have h₁ := (ha _ (mul_ne_zero hd.ne' ht)).1
  have h₂ := (hc _ (mul_ne_zero (neg_ne_zero.mpr (show 1 + δ ≠ 0 by positivity)) ht)).1
  rw [sliceTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hey := lineForm_bound hd (show 0 < ε / (3 * |δ * t * t|) by positivity)
    (slopeSlice f (δ * t)) (slopeSlice g t) (slopeSlice h (-(1 + δ) * t)) (hb t ht).2
  apply (mul_le_mul_of_nonneg_left hey (by positivity : 0 ≤ |t| / 3)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (by positivity) hA) (by positivity)) (by positivity : 0 ≤ |t| / 3)).trans
  exact le_of_eq (by field_simp)

private def truncatedSector (f g h : 𝓢(Plane, ℂ)) (ε : ℝ) : ℂ :=
  ∫ δ in Ioo (0 : ℝ) 1, ∫ t : ℝ, sliceTerm f g h ε δ t

private theorem det3_eq (x y : Plane) :
    det3 x y (-(x + y)) = 3 * (x 0 * y 1 - y 0 * x 1) := by
  simp [det3, Matrix.det_fin_three]
  ring

private abbrev Quad := (ℝ × ℝ) × ℝ × ℝ

/-- The map sending a pair of real numbers to the Euclidean vector with those coordinates
preserves Lebesgue measure. -/
public theorem plane_volume : MeasurePreserving (fun p : ℝ × ℝ => (!₂[p.1, p.2] :
    EuclideanSpace ℝ (Fin 2))) := by
  have h : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm :=
    PiLp.volume_preserving_ofLp (Fin 2)
  exact h.symm.comp (volume_preserving_finTwoArrow ℝ).symm

private def unpack (p : Quad) : Plane × Plane := (!₂[p.1.1, p.2.1], !₂[p.1.2, p.2.2])

private theorem unpack_volume : MeasurePreserving unpack := by
  have h₃ : MeasurePreserving (fun p : ℝ × ℝ × ℝ => (p.2.1, p.1, p.2.2)) := by
    have ha : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ) :=
      volume_preserving_prodAssoc
    exact ha.comp ((Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)).comp ha.symm)
  have ha : MeasurePreserving (MeasurableEquiv.prodAssoc : Quad ≃ᵐ ℝ × ℝ × ℝ × ℝ) :=
    volume_preserving_prodAssoc
  exact (plane_volume.prod plane_volume).comp
    (ha.symm.comp (((MeasurePreserving.id (volume : Measure ℝ)).prod h₃).comp ha))

private def rotate (w : Plane × Plane) : Plane × Plane := (w.2, -(w.1 + w.2))

private theorem rotate_volume : MeasurePreserving rotate := by
  have hm := ((MeasurePreserving.id (volume : Measure Plane)).prod
    (Measure.measurePreserving_neg volume)).comp (measurePreserving_prod_add_swap volume volume)
  rw [Measure.volume_eq_prod]
  unfold rotate
  simpa only [Function.comp_def, Prod.map_apply, id_eq, add_comm] using hm

private def kernel (f g h : 𝓢(Plane, ℂ)) (ε : ℝ) (w : Plane × Plane) :=
  if ε < |det3 w.1 w.2 (-(w.1 + w.2))| then
    f w.1 * g w.2 * h (-(w.1 + w.2)) / (det3 w.1 w.2 (-(w.1 + w.2)) : ℂ) else 0

private theorem kernel_integrable (f g h : 𝓢(Plane, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    Integrable (kernel f g h ε) := by
  have hc : Continuous (fun w : Plane × Plane => det3 w.1 w.2 (-(w.1 + w.2))) := by
    simp_rw [det3_eq]; fun_prop
  refine ((f.integrable.norm.mul_prod g.integrable.norm).mul_const
    (SchwartzMap.seminorm ℝ 0 0 h / ε)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    apply Measurable.ite (measurableSet_lt measurable_const hc.abs.measurable) _ measurable_const
    exact Measurable.div (by fun_prop) (Complex.continuous_ofReal.measurable.comp hc.measurable)
  refine Eventually.of_forall fun w => ?_
  have hn : 0 ≤ SchwartzMap.seminorm ℝ 0 0 h := apply_nonneg _ _
  unfold kernel
  split
  · rename_i he
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (h.norm_le_seminorm ℝ _)
      (abs_nonneg _)).trans (div_le_div_of_nonneg_left hn hε he.le)) (by positivity)
  · rw [norm_zero]; positivity

private theorem kernel_rotate (f g h : 𝓢(Plane, ℂ)) (ε : ℝ) (w : Plane × Plane) :
    kernel g h f ε (rotate w) = kernel f g h ε w := by
  have h₁ : -(w.2 + -(w.1 + w.2)) = w.1 := by abel
  have he : det3 w.2 (-(w.1 + w.2)) w.1 = det3 w.1 w.2 (-(w.1 + w.2)) := by
    simp [det3, Matrix.det_fin_three]; ring
  simp only [kernel, rotate, h₁, he]
  ring_nf

private theorem kernel_swap (f g h : 𝓢(Plane, ℂ)) (ε : ℝ) (w : Plane × Plane) :
    kernel g f h ε w.swap = -kernel f g h ε w := by
  have he : det3 w.2 w.1 (-(w.1 + w.2)) = -det3 w.1 w.2 (-(w.1 + w.2)) := by
    simp [det3, Matrix.det_fin_three]; ring
  simp only [kernel, Prod.fst_swap, Prod.snd_swap, add_comm w.2 w.1, he, abs_neg,
    Complex.ofReal_neg]
  split <;> ring

private abbrev ordered (s t : ℝ) := (0 < s ∧ s < t) ∨ (t < s ∧ s < 0)

private def piece (f g h : 𝓢(Plane, ℂ)) (ε : ℝ) (w : Plane × Plane) : ℂ := by
  classical
  exact if ordered (w.1 0) (w.2 0) then kernel f g h ε w else (0 : ℂ)

private theorem piece_integrable (f g h : 𝓢(Plane, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    Integrable (piece f g h ε) := by
  have hm : MeasurableSet {w : Plane × Plane | ordered (w.1 0) (w.2 0)} := by
    unfold ordered
    have h₁ : Measurable (fun w : Plane × Plane => w.1 0) := by fun_prop
    have h₂ : Measurable (fun w : Plane × Plane => w.2 0) := by fun_prop
    exact ((measurableSet_lt measurable_const h₁).inter (measurableSet_lt h₁ h₂)).union
      ((measurableSet_lt h₂ h₁).inter (measurableSet_lt h₁ measurable_const))
  refine ((kernel_integrable f g h hε).indicator hm).congr (Eventually.of_forall fun w => ?_)
  by_cases hw : ordered (w.1 0) (w.2 0) <;> simp [piece, hw]

/-- For three planar Schwartz functions, integrate the sign form on the slices at
`δ * t`, `t` and `-(1 + δ) * t` with factor `iπ |t| / 3` over real `t` and `0 < δ < 1`. -/
@[expose] public def sector (f g h : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) : ℂ :=
  ∫ δ in Ioo (0 : ℝ) 1, ∫ t : ℝ, (|t| / 3 : ℝ) * (Complex.I * π * signForm δ
    (slopeSlice f (δ * t)) (slopeSlice g t) (slopeSlice h (-(1 + δ) * t)))

private abbrev sameSide (s t : ℝ) := (0 < s ∧ 0 < t) ∨ (s < 0 ∧ t < 0)

private theorem order_pair (s t : ℝ) (h : s ≠ t) (K : ℂ) :
    (if ordered s t then K else 0) - (if ordered t s then -K else 0) =
    (if sameSide s t then K else 0) := by
  unfold ordered sameSide
  split_ifs <;> first | (solve | ring) | grind

private theorem order_sum (s t r : ℝ) (h : s + t + r = 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (hr : r ≠ 0) (K : ℂ) :
    (if sameSide s t then K else 0) + (if sameSide t r then K else 0) +
      (if sameSide r s then K else 0) = K := by
  have he : (sameSide s t ∧ ¬sameSide t r ∧ ¬sameSide r s) ∨
      (¬sameSide s t ∧ sameSide t r ∧ ¬sameSide r s) ∨
      (¬sameSide s t ∧ ¬sameSide t r ∧ sameSide r s) := by
    unfold sameSide
    rcases lt_or_gt_of_ne hs with h₁ | h₁ <;> rcases lt_or_gt_of_ne ht with h₂ | h₂ <;>
      rcases lt_or_gt_of_ne hr with h₃ | h₃ <;> first | (exfalso; linarith) | grind
  rcases he with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;> simp [h₁, h₂, h₃]

private theorem good_points : ∀ᵐ w : Plane × Plane,
    w.1 0 ≠ 0 ∧ w.2 0 ≠ 0 ∧ -(w.1 0 + w.2 0) ≠ 0 ∧ w.1 0 ≠ w.2 0 ∧
      w.2 0 ≠ -(w.1 0 + w.2 0) ∧ -(w.1 0 + w.2 0) ≠ w.1 0 := by
  have hn (x : ℝ) : ∀ᵐ y : ℝ, y ≠ x := by simp [ae_iff]
  have hv (x : ℝ) : ∀ᵐ v : Plane, v 0 ≠ x := by
    have hm := (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
    exact hm.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae (hn x))
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (by
    simp only [ne_eq, Set.ofPred_and]; measurability)).mpr
  filter_upwards [hv 0] with x hx
  filter_upwards [hv 0, hv (-x 0), hv (x 0), hv (-x 0 / 2), hv (-2 * x 0)] with y hy h₁ h₂ h₃ h₄
  exact ⟨hx, hy, fun he => h₁ (by linarith), h₂.symm,
    fun he => h₃ (by linarith), fun he => h₄ (by linarith)⟩

private theorem kernel_pieces (f g h : 𝓢(Plane, ℂ)) (ε : ℝ) :
    kernel f g h ε =ᵐ[volume] fun w =>
      (piece f g h ε w - piece g f h ε w.swap) +
      (piece g h f ε (rotate w) - piece h g f ε (rotate w).swap) +
      (piece h f g ε (rotate (rotate w)) - piece f h g ε (rotate (rotate w)).swap) := by
  filter_upwards [good_points] with w hw
  obtain ⟨hs, ht, hr, h₁, h₂, h₃⟩ := hw
  have he : rotate (rotate w) = (-(w.1 + w.2), w.1) := by
    simp only [rotate, Prod.mk.injEq, true_and]; abel
  simp only [piece, Prod.fst_swap, Prod.snd_swap, kernel_swap, kernel_rotate]
  have h₂' : (rotate w).1 0 ≠ (rotate w).2 0 := by simpa [rotate] using h₂
  have h₃' : (rotate (rotate w)).1 0 ≠ (rotate (rotate w)).2 0 := by simpa [he] using h₃
  rw [order_pair _ _ h₁, order_pair _ _ h₂', order_pair _ _ h₃', he]
  exact (order_sum (w.1 0) (w.2 0) ((rotate w).2 0) (by simp [rotate])
    hs ht hr (kernel f g h ε w)).symm

private theorem measurable_slice {X : Type*} [MeasurableSpace X] (f : 𝓢(Plane, ℂ))
    {s t : X → ℝ} (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun x => slopeSlice f (s x) (t x)) := by
  have hv : Measurable (fun x => (!₂[s x, s x * t x] : Plane)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
    apply Measurable.of_eval
    intro i
    fin_cases i
    · exact hs
    · exact hs.mul ht
  have he (x) : slopeSlice f (s x) (t x) =
      if s x = 0 then slopeSlice f 0 (t x) else f !₂[s x, s x * t x] := by
    split
    · rename_i hx; rw [hx]
    · exact slopeSlice_apply _ ‹_› _
  simp_rw [he]
  exact Measurable.ite (measurableSet_eq_fun hs measurable_const)
    ((slopeSlice f 0).continuous.measurable.comp ht) (f.continuous.measurable.comp hv)

private theorem measurable_sliceTerm (f g h : 𝓢(Plane, ℂ)) (ε : ℝ) :
    StronglyMeasurable (Function.uncurry (sliceTerm f g h ε)) := by
  unfold Function.uncurry sliceTerm lineForm
  refine StronglyMeasurable.mul (by fun_prop) ?_
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  let E := {p : (ℝ × ℝ) × ℝ | ε / (3 * |p.1.1 * p.1.2 * p.1.2|) < |p.2|}
  have hm : MeasurableSet E := measurableSet_lt (by fun_prop) (by fun_prop)
  change Measurable (E.indicator (fun p => (∫ u : ℝ,
    slopeSlice f (p.1.1 * p.1.2) u * slopeSlice g p.1.2 (u + p.2) *
    slopeSlice h (-(1 + p.1.1) * p.1.2) (u + p.2 / (1 + p.1.1))) / (p.2 : ℂ)))
  apply Measurable.indicator _ hm
  apply Measurable.div _ (by fun_prop)
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry
  apply Measurable.mul
  · apply Measurable.mul
    · apply measurable_slice <;> fun_prop
    · apply measurable_slice <;> fun_prop
  · apply measurable_slice <;> fun_prop

private theorem slice_majorant (f g h : 𝓢(Plane, ℂ)) : ∃ g₀ : ℝ → ℝ, Integrable g₀ ∧
    ∀ ε : ℝ, 0 < ε → ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ᵐ t : ℝ, ‖sliceTerm f g h ε δ t‖ ≤ g₀ t := by
  obtain ⟨K, hk⟩ := sliceTerm_bound f g h
  refine ⟨fun t => |K| * (1 + t ^ 2)⁻¹, integrable_inv_one_add_sq.const_mul _, ?_⟩
  intro ε hε δ hδ
  have ht : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  filter_upwards [ht] with t ht
  apply (hk ε hε δ hδ t ht).trans
  rw [← div_eq_mul_inv]
  apply (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans
  exact div_le_div_of_nonneg_left (abs_nonneg K) (by positivity)
    (by nlinarith [sq_abs t, abs_nonneg t])

private theorem tendsto_sector (f g h : 𝓢(Plane, ℂ)) :
    Tendsto (truncatedSector f g h) (𝓝[>] 0) (𝓝 (sector f g h)) := by
  obtain ⟨G, hG, hbound⟩ := slice_majorant f g h
  unfold truncatedSector sector
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ∫ t, G t)
    (Eventually.of_forall fun ε =>
      (measurable_sliceTerm f g h ε).integral_prod_right.aestronglyMeasurable)
    ?_ (integrableOn_const measure_Ioo_lt_top.ne) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with δ hδ
    exact norm_integral_le_of_norm_le hG (hbound ε hε δ hδ)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with δ hδ
  have hm (ε) : AEStronglyMeasurable (sliceTerm f g h ε δ) volume :=
    ((measurable_sliceTerm f g h ε).comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  refine tendsto_integral_filter_of_dominated_convergence G (Eventually.of_forall hm) ?_ hG ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε using hbound ε hε δ hδ
  have ht : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  filter_upwards [ht] with t ht
  have hd := hδ.1
  have hsmall : Tendsto (fun ε => ε / (3 * |δ * t * t|)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (α := ℝ) (x := 𝓝 0))).div_const (3 * |δ * t * t|), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_pos hε (by positivity)
  exact ((tendsto_lineForm hd _ _ _).comp hsmall).const_mul ((|t| / 3 : ℝ) : ℂ)

private theorem ordered_iff {t : ℝ} (ht : t ≠ 0) (δ : ℝ) :
    ordered (δ * t) t ↔ δ ∈ Ioo (0 : ℝ) 1 := by
  unfold ordered
  rcases lt_or_gt_of_ne ht with ht | ht
  · have h₁ : δ * t < 0 * t ↔ 0 < δ := by
      simpa only [mul_neg, neg_lt_neg_iff] using
        (show 0 * -t < δ * -t ↔ 0 < δ from mul_lt_mul_iff_left₀ (neg_pos.mpr ht))
    have h₂ : 1 * t < δ * t ↔ δ < 1 := by
      simpa only [mul_neg, neg_lt_neg_iff] using
        (show δ * -t < 1 * -t ↔ δ < 1 from mul_lt_mul_iff_left₀ (neg_pos.mpr ht))
    simp only [zero_mul, one_mul] at h₁ h₂
    rw [mem_Ioo]; grind
  · have h₁ : 0 * t < δ * t ↔ 0 < δ := mul_lt_mul_iff_left₀ ht
    have h₂ : δ * t < 1 * t ↔ δ < 1 := mul_lt_mul_iff_left₀ ht
    simp only [zero_mul, one_mul] at h₁ h₂
    rw [mem_Ioo]; grind

private theorem rescale (f : ℝ → ℂ) {s : ℝ} (hs : s ≠ 0) :
    (∫ x, f x) = ((|s| : ℝ) : ℂ) * ∫ u, f (s * u) := by
  rw [Measure.integral_comp_mul_left, Complex.real_smul, abs_inv, Complex.ofReal_inv,
    ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hs)), one_mul]

private def core (A B C : 𝓢(ℝ, ℂ)) (δ a u v : ℝ) : ℂ :=
  if a < |v| then A u * B (u + v) * C (u + v / (1 + δ)) / (v : ℂ) else 0

private theorem lineForm_core (A B C : 𝓢(ℝ, ℂ)) (δ : ℝ) {a : ℝ} (ha : 0 < a) :
    lineForm δ a A B C = ∫ u, ∫ v, core A B C δ a u v := by
  have h₁ := (measurePreserving_prod_add (volume : Measure ℝ) volume).integrable_comp_of_integrable
    (A.integrable.mul_prod B.integrable)
  have h₂ := h₁.mul_bdd (g := fun p : ℝ × ℝ => C (p.1 + p.2 / (1 + δ)))
    (c := SchwartzMap.seminorm ℝ 0 0 C) (by fun_prop)
    (Eventually.of_forall fun _ => C.norm_le_seminorm ℝ _)
  have hi : Integrable (Function.uncurry (core A B C δ a)) (volume.prod volume) := by
    refine (h₂.norm.div_const a).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold Function.uncurry core
      exact Measurable.ite (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp measurable_snd)) (by fun_prop) measurable_const
    · refine Eventually.of_forall fun p => ?_
      simp only [Function.uncurry, core, Function.comp_apply]
      split
      · rename_i hv
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
        exact div_le_div_of_nonneg_left (norm_nonneg _) ha hv.le
      rw [norm_zero]; positivity
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  by_cases hv : a < |v| <;> simp [core, indicator, hv, integral_div]

private theorem double_rescale (F : ℝ → ℝ → ℂ) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    (∫ x, ∫ y, F x y) = ∫ u, ∫ v, ((|s| * |t| : ℝ) : ℂ) * F (s * u) (t * (u + v)) := by
  rw [rescale (fun x => ∫ y, F x y) hs, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [rescale (F (s * u)) ht, ← integral_add_left_eq_self (fun v => F (s * u) (t * v)) u,
    integral_const_mul, Complex.ofReal_mul, mul_assoc]

private theorem change_slope (f g h : 𝓢(Plane, ℂ)) {δ t : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (ht : t ≠ 0) (ε u v : ℝ) :
    ((|δ * t| * |t| : ℝ) : ℂ) * piece f g h ε (!₂[δ * t, δ * t * u], !₂[t, t * (u + v)]) =
      (1 / 3 : ℂ) * core (slopeSlice f (δ * t)) (slopeSlice g t) (slopeSlice h (-(1 + δ) * t))
        δ (ε / (3 * |δ * t * t|)) u v := by
  let x : Plane := !₂[δ * t, δ * t * u]
  let y : Plane := !₂[t, t * (u + v)]
  have hd := hδ.1
  have hp : 0 < δ * t * t := by rw [mul_assoc, ← sq]; positivity
  have hj : |δ * t| * |t| = δ * t * t := by rw [← abs_mul, abs_of_pos hp]
  have hdet : det3 x y (-(x + y)) = 3 * (δ * t * t) * v := by
    rw [det3_eq]
    simp [x, y]; ring
  have hz : -(x + y) = !₂[-(1 + δ) * t, -(1 + δ) * t * (u + v / (1 + δ))] := by
    ext i
    fin_cases i <;> simp [x, y] <;> field_simp <;> ring
  have hcond : ε < |3 * (δ * t * t) * v| ↔ ε / (3 * |δ * t * t|) < |v| := by
    rw [div_lt_iff₀' (by positivity), abs_mul (3 * _), abs_of_pos (by positivity :
      0 < 3 * (δ * t * t)), abs_of_pos hp]
  have ho : ordered (x 0) (y 0) := (ordered_iff ht δ).mpr hδ
  change _ * piece f g h ε (x,y) = _
  simp only [piece, ho, ite_true, kernel, hdet, hcond, core]
  split
  · rw [slopeSlice_apply _ (mul_ne_zero hd.ne' ht), slopeSlice_apply _ ht,
      slopeSlice_apply _ (mul_ne_zero (neg_ne_zero.mpr (by positivity : 1 + δ ≠ 0)) ht), hz, hj]
    change _ * (f x * g y * _ / _) = 1 / 3 * (f x * g y * _ / _)
    have he : ((δ * t * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    rw [Complex.ofReal_mul  _ v, Complex.ofReal_mul 3, Complex.ofReal_ofNat]
    by_cases hv : v = 0
    · simp [hv]
    generalize ((δ * t * t : ℝ) : ℂ) = d at he ⊢
    have hv' := Complex.ofReal_ne_zero.mpr hv
    field_simp
  · simp

private theorem piece_section (f g h : 𝓢(Plane, ℂ)) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : t ≠ 0) :
    (∫ s : ℝ, ∫ y : ℝ, ∫ z : ℝ, piece f g h ε (!₂[s, y], !₂[t, z])) =
      ∫ δ in Ioo (0 : ℝ) 1, sliceTerm f g h ε δ t := by
  rw [← integral_indicator measurableSet_Ioo,
    rescale (fun s => ∫ y : ℝ, ∫ z : ℝ, piece f g h ε (!₂[s, y], !₂[t, z])) ht,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun δ => ?_)
  dsimp only
  rw [mul_comm t δ]
  by_cases hδ : δ ∈ Ioo (0 : ℝ) 1
  · have hd := hδ.1
    rw [indicator_of_mem hδ, double_rescale (fun y z => piece f g h ε (!₂[δ * t, y], !₂[t, z]))
      (mul_ne_zero hd.ne' ht) ht, sliceTerm, lineForm_core _ _ _ _ (by positivity)]
    simp_rw [change_slope f g h hδ ht, integral_const_mul]
    push_cast; ring
  · have ho := mt (ordered_iff ht δ).mp hδ
    simp [piece, ho, indicator_of_notMem hδ]

private theorem piece_integral (f g h : 𝓢(Plane, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    (∫ w, piece f g h ε w) = truncatedSector f g h ε := by
  have hem : MeasurableEmbedding unpack := by
    apply unpack_volume.measurable.measurableEmbedding
    intro p q hp
    have h₁ := congrArg (fun w : Plane × Plane => w.1 0) hp
    have h₂ := congrArg (fun w : Plane × Plane => w.1 1) hp
    have h₃ := congrArg (fun w : Plane × Plane => w.2 0) hp
    have h₄ := congrArg (fun w : Plane × Plane => w.2 1) hp
    exact Prod.ext (Prod.ext h₁ h₃) (Prod.ext h₂ h₄)
  let F := piece f g h ε ∘ unpack
  have hi : Integrable F := unpack_volume.integrable_comp_of_integrable (piece_integrable f g h hε)
  have hi' : Integrable (fun p : ℝ × ℝ => ∫ y : ℝ × ℝ, F (p, y)) := hi.integral_prod_left
  have he : (∫ p : Quad, F p) =
      ∫ p : ℝ × ℝ, ∫ y : ℝ, ∫ z : ℝ, piece f g h ε (!₂[p.1, y], !₂[p.2, z]) := by
    rw [Measure.volume_eq_prod, integral_prod F hi]
    apply integral_congr_ae
    filter_upwards [hi.prod_right_ae] with p hp
    exact integral_prod _ hp
  have he' : Integrable (fun p : ℝ × ℝ =>
      ∫ y : ℝ, ∫ z : ℝ, piece f g h ε (!₂[p.1, y], !₂[p.2, z])) := by
    apply hi'.congr
    filter_upwards [hi.prod_right_ae] with p hp
    exact integral_prod _ hp
  obtain ⟨G, hG, hb⟩ := slice_majorant f g h
  have hs : Integrable (Function.uncurry (sliceTerm f g h ε))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
    apply (integrable_prod_iff (measurable_sliceTerm f g h ε).aestronglyMeasurable).mpr
    have hm (δ) : AEStronglyMeasurable (sliceTerm f g h ε δ) volume :=
      ((measurable_sliceTerm f g h ε).comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with δ hδ
      exact hG.mono' (hm δ) (hb ε hε δ hδ)
    · refine (integrableOn_const (C := ∫ t, G t) measure_Ioo_lt_top.ne).mono'
        ((measurable_sliceTerm f g h ε).norm.integral_prod_right'.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with δ hδ
      change ‖∫ t, ‖sliceTerm f g h ε δ t‖‖ ≤ ∫ t, G t
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact integral_mono_ae (hG.mono' (hm δ) (hb ε hε δ hδ)).norm hG (hb ε hε δ hδ)
  rw [← unpack_volume.integral_comp hem, show (∫ p, piece f g h ε (unpack p)) = _ from he,
    Measure.volume_eq_prod, integral_prod_symm _ he', truncatedSector, integral_integral_swap hs]
  apply integral_congr_ae
  have ht : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  filter_upwards [ht] with t ht using piece_section f g h hε ht

private theorem truncated_eq (f g h : 𝓢(Plane, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    truncatedDeterminantalForm f g h ε =
      truncatedSector f g h ε - truncatedSector g f h ε +
      truncatedSector g h f ε - truncatedSector h g f ε +
      truncatedSector h f g ε - truncatedSector f h g ε := by
  let p (f g h : 𝓢(Plane, ℂ)) (w : Plane × Plane) := piece f g h ε w - piece g f h ε w.swap
  have hi (f g h) : Integrable (p f g h) :=
    (piece_integrable f g h hε).sub (piece_integrable g f h hε).swap
  have he (f g h) : (∫ w, p f g h w) = truncatedSector f g h ε - truncatedSector g f h ε := by
    unfold p
    have hg : Integrable (fun w : Plane × Plane => piece g f h ε w.swap) :=
      (piece_integrable g f h hε).swap
    rw [integral_sub (piece_integrable f g h hε) hg, Measure.volume_eq_prod, integral_prod_swap]
    exact congrArg₂ (· - ·) (piece_integral f g h hε) (piece_integral g f h hε)
  have hem : MeasurableEmbedding rotate := by
    apply rotate_volume.measurable.measurableEmbedding
    intro w w' hh
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj hh
    rw [he₁, neg_inj, add_left_inj] at he₂
    exact Prod.ext he₂ he₁
  have h₁ := rotate_volume.integrable_comp_of_integrable (hi g h f)
  have h₂ := rotate_volume.integrable_comp_of_integrable
    (rotate_volume.integrable_comp_of_integrable (hi h f g))
  have hmain : truncatedDeterminantalForm f g h ε = ∫ w, kernel f g h ε w := by
    unfold truncatedDeterminantalForm
    exact integral_congr_ae (Eventually.of_forall fun w => by
      simp [kernel, indicator])
  rw [hmain, integral_congr_ae (kernel_pieces f g h ε)]
  change (∫ w, p f g h w + (p g h f ∘ rotate) w + ((p h f g ∘ rotate) ∘ rotate) w) = _
  have hi' : Integrable (fun w => p f g h w + (p g h f ∘ rotate) w) := (hi f g h).add h₁
  have hiR (q : Plane × Plane → ℂ) : (∫ w, (q ∘ rotate) w) = ∫ w, q w :=
    rotate_volume.integral_comp hem q
  rw [integral_add hi' h₂, integral_add (hi f g h) h₁, hiR, hiR, hiR, he, he, he]
  abel

/-- For complex Schwartz functions `f, g, h` on `ℝ²`, the truncated determinantal form tends as
`ε → 0⁺` to the alternating sum of `sector` over all six permutations of the inputs, with
positive sign for even permutations. -/
public theorem tendsto_truncated (f g h : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Tendsto (truncatedDeterminantalForm f g h) (𝓝[>] 0)
      (𝓝 (sector f g h - sector g f h + sector g h f - sector h g f +
        sector h f g - sector f h g)) := by
  refine (((((tendsto_sector f g h).sub (tendsto_sector g f h)).add
    (tendsto_sector g h f)).sub (tendsto_sector h g f)).add
      (tendsto_sector h f g) |>.sub (tendsto_sector f h g)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using (truncated_eq f g h hε).symm

end MathlibExt.Analysis.Determinantal
