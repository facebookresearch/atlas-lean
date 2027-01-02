/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.Signals.FourierConventions
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import MathlibExt.Analysis.SineIntegral

/-!
# Symmetric Fourier inversion at a jump

Let $f : \mathbb R \to \mathbb C$ be integrable and $C^1$ outside a finite set, with finite
one-sided limits of both $f$ and $f'$ at each point of that set. At every jump, the inverse
Fourier integrals over $[-R,R]$ converge as $R \to \infty$ to the average of the two
one-sided limits of $f$.
-/

open Filter Function MeasureTheory Set ControlTheory
open scoped Real Topology FourierTransform
open MathlibExt.Analysis.SineIntegral

namespace MathlibExt.Analysis.Fourier

private lemma symmetric_integral_eq_sinc {f : ℝ → ℂ} (hf : Integrable f) (x R : ℝ) :
    (∫ k in -R..R, fourierAngular f k / (2 * π) * Complex.exp (↑(k * x) * Complex.I)) =
      (∫ t : ℝ, (↑(R * Real.sinc (t * R)) : ℂ) * f (t + x)) / π := by
  have hshift (k : ℝ) :
      fourierAngular f k / (2 * π) * Complex.exp (↑(k * x) * Complex.I) =
        fourierAngular (fun t ↦ f (t + x)) k / (2 * π) := by
    have h := fourierAngular_shift (f := f) (-x) k
    simp only [sub_neg_eq_add, neg_mul, neg_neg, mul_comm x k] at h
    rw [h]
    ring
  simp_rw [hshift, intervalIntegral.integral_div, fourierAngular]
  have hi : Integrable (uncurry fun k t : ℝ ↦
      Complex.exp (↑(-(k * t)) * Complex.I) * f (t + x))
      ((volume.restrict (uIoc (-R) R)).prod volume) := by
    have : IsFiniteMeasure (volume.restrict (uIoc (-R) R)) := by unfold uIoc; infer_instance
    apply ((hf.comp_add_right x).comp_snd _).bdd_mul (c := 1)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · exact Eventually.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le
  rw [intervalIntegral_integral_swap hi]
  have hker (t : ℝ) (ht : t ≠ 0) :
      (∫ k in -R..R, Complex.exp (↑(-(k * t)) * Complex.I)) =
        2 * (↑(R * Real.sinc (t * R)) : ℂ) := by
    simp_rw [← mul_neg]
    rw [intervalIntegral.integral_comp_mul_right (fun u : ℝ ↦ Complex.exp (u * Complex.I))
      (neg_ne_zero.mpr ht), neg_mul, integral_exp_mul_I_eq_sinc, mul_neg, Real.sinc_neg,
      mul_comm R t, Complex.real_smul]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ht]
  rw [← mul_div_mul_left _ (π : ℂ) (two_ne_zero : (2 : ℂ) ≠ 0), ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0 : ℝ)] with t ht
  rw [intervalIntegral.integral_mul_const, hker t ht, mul_assoc]

private lemma tendsto_sinc_remainder {g : ℝ → ℂ}
    (hq : Integrable (fun t : ℝ ↦ t⁻¹ • g t)) :
    Tendsto (fun R : ℝ ↦ ∫ t : ℝ, (↑(R * Real.sinc (t * R)) : ℂ) * g t) atTop (𝓝 0) := by
  let q (t : ℝ) := t⁻¹ • g t
  change Integrable q at hq
  have h₁ : Tendsto (fun R : ℝ ↦ fourierAngular q (-R)) atTop (𝓝 0) := by
    simp_rw [fourierAngular_eq]
    exact (Real.zero_at_infty_fourier q).comp
      ((tendsto_neg_atTop_atBot.atBot_div_const (by positivity : 0 < 2 * π)).mono_right
        atBot_le_cocompact)
  have h₂ : Tendsto (fourierAngular q) atTop (𝓝 0) := by
    simp_rw [show fourierAngular q = fun R ↦ 𝓕 q (R / (2 * π)) from funext fourierAngular_eq]
    exact (Real.zero_at_infty_fourier q).comp
      ((tendsto_id.atTop_div_const (by positivity : 0 < 2 * π)).mono_right atTop_le_cocompact)
  have hi (R : ℝ) : Integrable (fun t : ℝ ↦ Complex.exp (↑(-(R * t)) * Complex.I) * q t) := by
    apply Integrable.bdd_mul (c := 1) hq (Continuous.aestronglyMeasurable (by fun_prop))
    exact Eventually.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le
  have h := (h₁.sub h₂).div_const (2 * Complex.I)
  rw [sub_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  unfold fourierAngular
  rw [← integral_sub (hi (-R)) (hi R), ← integral_div]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0 : ℝ)] with t ht
  simp only [q, neg_mul, neg_neg, mul_comm R t, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin,
    Real.sinc_of_ne_zero (mul_ne_zero ht hR.ne'), Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ht, Complex.ofReal_ne_zero.mpr hR.ne']
  ring

-- At a finite endpoint use the trace, rather than the assigned point value, in the slope.
private lemma tendsto_trace_slope {f : ℝ → ℂ} {s : Set ℝ} (hs : s.Finite)
    (hf : DifferentiableOn ℝ f sᶜ) {x : ℝ} {u : Set ℝ} (hu : u = Iio x ∨ u = Ioi x)
    {a b : ℂ} (ha : Tendsto f (𝓝[u] x) (𝓝 a)) (hb : Tendsto (deriv f) (𝓝[u] x) (𝓝 b)) :
    Tendsto (fun y ↦ (y - x)⁻¹ • (f y - a)) (𝓝[u] x) (𝓝 b) := by
  have hx : x ∉ u := by rcases hu with rfl | rfl <;> simp
  have hne : ∀ᶠ y in 𝓝[u] x, y ≠ x := by
    filter_upwards [self_mem_nhdsWithin] with y hy h using hx (h ▸ hy)
  have hs' : sᶜ ∈ 𝓝[u] x :=
    (nhdsWithin_mono x (show u ⊆ {x}ᶜ from subset_compl_singleton_iff.mpr hx)).trans
      (nhdsNE_le_cofinite x) hs.compl_mem_cofinite
  have hd : DifferentiableOn ℝ (update f x a) (sᶜ ∩ u) :=
    (hf.mono inter_subset_left).congr fun y hy ↦
      update_of_ne (show y ≠ x from fun h ↦ hx (h ▸ hy.2)) _ _
  have hc : ContinuousWithinAt (update f x a) (sᶜ ∩ u) x := by
    unfold ContinuousWithinAt
    rw [update_self, nhdsWithin_inter_of_mem hs']
    exact ha.congr' (hne.mono fun y hy ↦ (update_of_ne hy _ _).symm)
  have hd' : Tendsto (deriv (update f x a)) (𝓝[u] x) (𝓝 b) := by
    refine hb.congr' (hne.mono fun y hy ↦ ?_)
    exact EventuallyEq.deriv_eq ((eventually_ne_nhds hy).mono fun t ht ↦ (update_of_ne ht _ _).symm)
  have hdu : HasDerivWithinAt (update f x a) b u x := by
    have hm : sᶜ ∩ u ∈ 𝓝[u] x := inter_mem hs' self_mem_nhdsWithin
    rcases hu with rfl | rfl
    · exact (hasDerivWithinAt_Iic_of_tendsto_deriv hd hc hm hd').mono Iio_subset_Iic_self
    · exact (hasDerivWithinAt_Ici_of_tendsto_deriv hd hc hm hd').mono Ioi_subset_Ici_self
  refine ((hasDerivWithinAt_iff_tendsto_slope' hx).mp hdu).congr' ?_
  filter_upwards [hne] with y hy
  rw [slope_def_module, update_self, update_of_ne hy]

private lemma integrable_quotient {g : ℝ → ℂ} (hg : Integrable g) {a b : ℂ}
    (hl : Tendsto (fun t : ℝ ↦ t⁻¹ • g t) (𝓝[<] 0) (𝓝 a))
    (hr : Tendsto (fun t : ℝ ↦ t⁻¹ • g t) (𝓝[>] 0) (𝓝 b)) :
    Integrable (fun t : ℝ ↦ t⁻¹ • g t) := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ t⁻¹ • g t) volume :=
    measurable_inv.aestronglyMeasurable.smul hg.aestronglyMeasurable
  have hnear : IntegrableAtFilter (fun t : ℝ ↦ t⁻¹ • g t) (𝓝[≠] 0) volume := by
    rw [← nhdsLT_sup_nhdsGT, IntegrableAtFilter.sup_iff]
    exact ⟨hl.integrableAtFilter hm.stronglyMeasurableAtFilter (volume.finiteAt_nhdsWithin _ _),
      hr.integrableAtFilter hm.stronglyMeasurableAtFilter (volume.finiteAt_nhdsWithin _ _)⟩
  obtain ⟨s, hs, hi⟩ := hnear
  obtain ⟨u, hu, hus⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hs
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hu
  have hball : IntegrableOn (fun t : ℝ ↦ t⁻¹ • g t) (Metric.ball 0 ε) := by
    refine (hi.union (integrableOn_singleton (x := (0 : ℝ)) (hx := by simp))).mono_set ?_
    intro t ht
    by_cases h : t = 0
    · exact Or.inr h
    · exact Or.inl (hus ⟨hsub ht, h⟩)
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0 : ℝ) ε)]
  apply hball.union
  apply hg.integrableOn.bdd_smul ε⁻¹ measurable_inv.aestronglyMeasurable
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with t ht
  simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at ht
  rw [norm_inv]
  exact inv_anti₀ hε ht

private lemma sinc_integral_interval (R a b : ℝ) (hab : a ≤ b) (z : ℂ) :
    (∫ t : ℝ, (↑(R * Real.sinc (t * R)) : ℂ) * (Ioc a b).indicator (fun _ ↦ z) t) =
      ↑(sineIntegral (R * b) - sineIntegral (R * a)) * z := by
  simp_rw [← indicator_mul_right (Ioc a b) (fun t ↦ (↑(R * Real.sinc (t * R)) : ℂ))]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    ← integral_mul_sinc, ← integral_mul_sinc]
  have h : Continuous (fun t : ℝ ↦ R * Real.sinc (t * R)) :=
    continuous_const.mul (Real.continuous_sinc.comp (continuous_id.mul continuous_const))
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 a)
    (h.intervalIntegrable a b), add_sub_cancel_left]

/-- **Symmetric Fourier inversion at a jump on the line.** Let $f : \mathbb R \to \mathbb C$
be Lebesgue integrable and $C^1$ off a finite set $S$. At every point of $S$, suppose both
$f$ and $f'$ have finite limits from the left and from the right. At any $x$ with
$f(x-) \ne f(x+)$, set $C(k) = (2\pi)^{-1}\int_{\mathbb R} f(y)e^{-iky}\,dy$. Then

$$\lim_{R\to\infty}\int_{-R}^R C(k)e^{ikx}\,dk = \frac{f(x-)+f(x+)}{2}.$$

There is no restriction on the assigned value $f(x)$. The two frequency endpoints use
the same cutoff $R$; no limit with independent cutoffs is asserted.

Source: [V. Ivrii, *Partial Differential Equations* (7 June 2021 snapshot, Definition 5.1.1,
(5.1.8)–(5.1.9), pp. 177–178, and Appendix 5.1.B, (5.1.B.2), (5.1.B.4), (5.1.B.6),
(5.1.B.8), pp. 183–184)][ivrii2021pde] (not read; unverified). The result under the stated
integrability and regularity hypotheses is derived here. -/
public theorem tendsto_symmetric_fourierIntegral_of_jump {f : ℝ → ℂ} (hf : Integrable f)
    {s : Set ℝ} (hs : s.Finite) (hc : ContDiffOn ℝ 1 f sᶜ)
    (hends : ∀ y ∈ s, Tendsto f (𝓝[<] y) (𝓝 (leftLim f y)) ∧
      Tendsto f (𝓝[>] y) (𝓝 (rightLim f y)) ∧
      Tendsto (deriv f) (𝓝[<] y) (𝓝 (leftLim (deriv f) y)) ∧
      Tendsto (deriv f) (𝓝[>] y) (𝓝 (rightLim (deriv f) y)))
    {x : ℝ} (hjump : leftLim f x ≠ rightLim f x) :
    Tendsto (fun R : ℝ ↦ ∫ k in -R..R,
      fourierAngular f k / (2 * π) * Complex.exp (↑(k * x) * Complex.I))
      atTop (𝓝 ((leftLim f x + rightLim f x) / 2)) := by
  have hx : x ∈ s := by
    by_contra h
    have hfx := hc.continuousOn.continuousAt (hs.isClosed.isOpen_compl.mem_nhds h)
    exact hjump ((leftLim_eq_of_tendsto hfx.continuousWithinAt).trans
      (rightLim_eq_of_tendsto hfx.continuousWithinAt).symm)
  obtain ⟨hl, hr, hdl, hdr⟩ := hends x hx
  let l := (Ioc (-1 : ℝ) 0).indicator (fun _ ↦ leftLim f x)
  let r := (Ioc (0 : ℝ) 1).indicator (fun _ ↦ rightLim f x)
  let g (t : ℝ) := f (t + x) - (l t + r t)
  have hi (a b : ℝ) (z : ℂ) : Integrable ((Ioc a b).indicator (fun _ ↦ z)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (measure_Ioc_lt_top.ne))
  have hil : Integrable l := hi _ _ _
  have hir : Integrable r := hi _ _ _
  have hg : Integrable g := (hf.comp_add_right x).sub (hil.add hir)
  have hd := hc.differentiableOn one_ne_zero
  have ht : Tendsto (fun t : ℝ ↦ t + x) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).add_const x
  have hq : Integrable (fun t : ℝ ↦ t⁻¹ • g t) := by
    refine integrable_quotient hg (a := leftLim (deriv f) x) (b := rightLim (deriv f) x) ?_ ?_
    · have h : Tendsto (fun t : ℝ ↦ t + x) (𝓝[<] 0) (𝓝[<] x) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t ht using add_lt_of_neg_left _ ht
      refine ((tendsto_trace_slope hs hd (.inl rfl) hl hdl).comp h).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with t ht
      simp [g, l, r, indicator_of_mem (show t ∈ Ioc (-1 : ℝ) 0 from ⟨ht.1, ht.2.le⟩),
        indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h ↦ ht.2.not_ge h.1.le)]
    · have h : Tendsto (fun t : ℝ ↦ t + x) (𝓝[>] 0) (𝓝[>] x) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t ht using lt_add_of_pos_left _ ht
      refine ((tendsto_trace_slope hs hd (.inr rfl) hr hdr).comp h).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      simp [g, l, r, indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht.1, ht.2.le⟩),
        indicator_of_notMem (show t ∉ Ioc (-1 : ℝ) 0 from fun h ↦ ht.1.not_ge h.2)]
  have hsi : Tendsto (fun R ↦ (sineIntegral R : ℂ)) atTop (𝓝 (↑(π / 2 : ℝ) : ℂ)) :=
    tendsto_ofReal_iff.mpr tendsto_sineIntegral_atTop
  have h := ((tendsto_sinc_remainder hq).add (hsi.mul_const (leftLim f x + rightLim f x))).div_const
    (π : ℂ)
  rw [zero_add, Complex.ofReal_div, Complex.ofReal_ofNat,
    show (π : ℂ) / 2 * (leftLim f x + rightLim f x) / π = (leftLim f x + rightLim f x) / 2 by
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]] at h
  refine h.congr fun R ↦ ?_
  rw [symmetric_integral_eq_sinc hf]
  let K (t : ℝ) := (↑(R * Real.sinc (t * R)) : ℂ)
  have hk {p : ℝ → ℂ} (hp : Integrable p) : Integrable (fun t ↦ K t * p t) := by
    apply hp.bdd_mul (c := |R|)
    · exact (Complex.continuous_ofReal.comp (continuous_const.mul
        (Real.continuous_sinc.comp (continuous_id.mul continuous_const)))).aestronglyMeasurable
    · apply Eventually.of_forall
      intro t
      simp only [K, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)
  have hstep : (∫ t, K t * (l t + r t)) = (sineIntegral R : ℂ) * (leftLim f x + rightLim f x) := by
    simp_rw [mul_add, integral_add (hk hil) (hk hir)]
    unfold K l r
    rw [sinc_integral_interval R (-1) 0 (by norm_num), sinc_integral_interval R 0 1 zero_le_one]
    simp [sineIntegral_neg, sineIntegral_zero]
  have hsum : Integrable (fun t ↦ l t + r t) := hil.add hir
  rw [← hstep, ← integral_add (hk hg) (hk hsum)]
  simp only [g, ← mul_add, sub_add_cancel, K]

end MathlibExt.Analysis.Fourier
