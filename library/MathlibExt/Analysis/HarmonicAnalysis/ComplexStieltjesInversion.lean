/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.VectorMeasure.ComplexIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.Analysis.Complex.RectilinearCycle
import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-sided Stieltjes inversion for complex measures

The jump across the real axis recovers the mass of an open interval plus half of each
endpoint mass. These limits determine the complex measure.
-/

open MeasureTheory Filter Real Set
open scoped ComplexConjugate Topology
open MathlibExt.MeasureTheory.Function MathlibExt.MeasureTheory.VectorMeasure

namespace MathlibExt.MeasureTheory.ComplexMeasure

noncomputable section

private lemma norm_sub_inv_le {z : ℂ} (hz : z.im ≠ 0) (t : ℝ) :
    ‖((t : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
  rw [norm_inv]
  apply inv_anti₀ (abs_pos.mpr hz)
  simpa using Complex.abs_im_le_norm ((t : ℂ) - z)

/-- The Stieltjes kernel at a nonreal complex number $z$ is the bounded measurable function
$t \mapsto (t-z)^{-1}$ on $\mathbb R$. On the real axis we set the kernel to zero. -/
public def stieltjesKernel (z : ℂ) : BoundedMeasurableFunction ℝ :=
  if hz : z.im = 0 then 0 else
    BoundedMeasurableFunction.ofBound (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹)
      (by fun_prop) |z.im|⁻¹ (by exact norm_sub_inv_le hz)

/-- For a complex Borel measure $\mu$ on $\mathbb R$ of finite total variation, its Stieltjes
transform is $F_\mu(z) = \int_{\mathbb R} (t-z)^{-1}\,d\mu(t)$ for nonreal $z$. We set
$F_\mu(z)=0$ for real $z$. -/
public def stieltjesTransform (μ : ComplexMeasure ℝ) (z : ℂ) : ℂ :=
  complexIntegral μ (stieltjesKernel z)

private lemma kernel_apply {z : ℂ} (hz : z.im ≠ 0) (t : ℝ) :
    stieltjesKernel z t = ((t : ℂ) - z)⁻¹ := by
  simp [stieltjesKernel, hz]

/-- For a real point $t$ and a complex mass $c$, the Stieltjes transform of $c\delta_t$ at a
nonreal complex number $z$ is $(t-z)^{-1}c$. -/
public lemma stieltjesTransform_dirac (t : ℝ) (c : ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    stieltjesTransform (VectorMeasure.dirac t c) z = ((t : ℂ) - z)⁻¹ * c := by
  rw [stieltjesTransform, complexIntegral_dirac, kernel_apply hz]

/-- For every complex Borel measure $\mu$ of finite total variation on $\mathbb R$ and every
real $x$, the Stieltjes transform $F_\mu(x)$ is zero by convention. -/
public lemma stieltjesTransform_ofReal (μ : ComplexMeasure ℝ) (x : ℝ) :
    stieltjesTransform μ x = 0 := by
  simp [stieltjesTransform, stieltjesKernel]

-- Use the underlying closed submodule for Banach-valued interval integration.
private abbrev kernelSpace := (boundedMeasurableFunctions ℝ).toSubalgebra.toSubmodule

private def slice (y x : ℝ) : ↥kernelSpace := stieltjesKernel (x + y * Complex.I)

private lemma continuous_kernel {y : ℝ} (hy : y ≠ 0) : Continuous (slice y) := by
  have hi (x : ℝ) : ((x : ℂ) + y * Complex.I).im = y := by simp
  have hn (t x : ℝ) : (t : ℂ) - (x + y * Complex.I) ≠ 0 := by
    intro h
    apply hy
    simpa using congrArg Complex.im (sub_eq_zero.mp h).symm
  have hb (t x : ℝ) : ‖((t : ℂ) - (x + y * Complex.I))⁻¹‖ ≤ |y|⁻¹ := by
    simpa only [hi] using norm_sub_inv_le (z := x + y * Complex.I) (by rwa [hi]) t
  refine LipschitzWith.continuous (K := ⟨|y|⁻¹ ^ 2, by positivity⟩) ?_
  refine lipschitzWith_iff_norm_sub_le.mpr fun x u ↦ ?_
  apply lp.norm_le_of_forall_le (f := (slice y x - slice y u).val)
    (C := |y|⁻¹ ^ 2 * ‖x - u‖) (by positivity)
  intro t
  change ‖stieltjesKernel (x + y * Complex.I) t - stieltjesKernel (u + y * Complex.I) t‖ ≤
    |y|⁻¹ ^ 2 * ‖x - u‖
  rw [kernel_apply (by rwa [hi]), kernel_apply (by rwa [hi]), inv_sub_inv' (hn t x) (hn t u),
    show (t : ℂ) - (u + y * Complex.I) - (t - (x + y * Complex.I)) = ↑(x - u) by
      push_cast; ring, norm_mul, norm_mul, Complex.norm_real]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (hb t x) (norm_nonneg _)) (hb t u)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

private def jump (y x : ℝ) : ↥kernelSpace :=
  stieltjesKernel (x + y * Complex.I) - stieltjesKernel (x - y * Complex.I)

private lemma jump_integrable {y : ℝ} (hy : y ≠ 0) (a b : ℝ) :
    IntervalIntegrable (jump y) volume a b := by
  have h : jump y = slice y - slice (-y) := by
    funext x
    simp only [jump, Pi.sub_apply, slice, Complex.ofReal_neg, neg_mul,
      sub_eq_add_neg (x : ℂ) (y * Complex.I)]
  rw [h]
  exact ((continuous_kernel hy).sub (continuous_kernel (neg_ne_zero.mpr hy))).intervalIntegrable a b

private lemma jump_apply {y : ℝ} (hy : y ≠ 0) (x t : ℝ) :
    (jump y x).val t = 2 * Complex.I * ↑(y / ((x - t) ^ 2 + y ^ 2)) := by
  let w := (t : ℂ) - (x + y * Complex.I)
  have hc : (t : ℂ) - (x - y * Complex.I) = conj w := by
    simp [w, sub_eq_add_neg]
  have hi : w⁻¹.im = y / ((x - t) ^ 2 + y ^ 2) := by
    rw [sub_sq_comm x t]
    simp [Complex.inv_im, Complex.normSq_apply, w, pow_two]
  change stieltjesKernel (x + y * Complex.I) t - stieltjesKernel (x - y * Complex.I) t = _
  rw [kernel_apply (by simpa using hy), kernel_apply (by simpa using hy), hc,
    ← map_inv₀, Complex.sub_conj, hi]
  push_cast
  ring

private def integratedJump (a b y : ℝ) : BoundedMeasurableFunction ℝ :=
  (2 * (π : ℂ) * Complex.I)⁻¹ • ∫ x in a..b, jump y x

private lemma integratedJump_apply {y : ℝ} (hy : y ≠ 0) (a b t : ℝ) :
    integratedJump a b y t = ↑((arctan ((b - t) / y) - arctan ((a - t) / y)) / π) := by
  have : CompleteSpace ↥kernelSpace := (isClosed_boundedMeasurableFunctions ℝ).completeSpace_coe
  let ev := (lp.evalCLM ℂ (fun _ : ℝ ↦ ℂ) ⊤ t).comp kernelSpace.subtypeL
  change (2 * (π : ℂ) * Complex.I)⁻¹ * ev (∫ x in a..b, jump y x) = _
  rw [← ev.intervalIntegral_comp_comm (jump_integrable hy a b)]
  change (2 * (π : ℂ) * Complex.I)⁻¹ * (∫ x in a..b, (jump y x).val t) = _
  simp_rw [jump_apply hy]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_comp_sub_right (fun x ↦ y / (x ^ 2 + y ^ 2)) t,
    Complex.integral_div_add_sq hy, Complex.ofReal_div]
  field_simp

private lemma tends_pairing (μ : ComplexMeasure ℝ) (f : ℝ → BoundedMeasurableFunction ℝ)
    (g : BoundedMeasurableFunction ℝ) (hb : ∀ y > 0, ∀ t, ‖f y t‖ ≤ 1)
    (hl : ∀ t, Tendsto (fun y ↦ f y t) (𝓝[>] 0) (𝓝 (g t))) :
    Tendsto (fun y ↦ complexIntegral μ (f y)) (𝓝[>] 0) (𝓝 (complexIntegral μ g)) := by
  have : IsFiniteMeasure μ.variation := MeasureTheory.ComplexMeasure.isFiniteMeasure_variation μ
  unfold complexIntegral
  apply VectorMeasure.tendsto_integral_filter_of_norm_le_const
  · exact .of_forall fun y ↦ (f y).measurable.aestronglyMeasurable
  · refine ⟨1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy using .of_forall (hb y hy)
  · exact .of_forall hl

private def weight (a b : ℝ) : BoundedMeasurableFunction ℝ :=
  BoundedMeasurableFunction.indicator (Ioo a b) measurableSet_Ioo +
    BoundedMeasurableFunction.indicatorConst {a} (measurableSet_singleton a) (1 / 2) +
    BoundedMeasurableFunction.indicatorConst {b} (measurableSet_singleton b) (1 / 2)

private lemma weight_apply {a b : ℝ} (hab : a < b) (t : ℝ) :
    weight a b t = if a < t ∧ t < b then 1 else if t = a ∨ t = b then 1 / 2 else 0 := by
  change BoundedMeasurableFunction.indicator (Ioo a b) measurableSet_Ioo t +
    BoundedMeasurableFunction.indicatorConst {a} (measurableSet_singleton a) (1 / 2) t +
    BoundedMeasurableFunction.indicatorConst {b} (measurableSet_singleton b) (1 / 2) t = _
  simp only [BoundedMeasurableFunction.indicator_apply,
    BoundedMeasurableFunction.indicatorConst_apply, Set.indicator, mem_Ioo, mem_singleton_iff]
  grind

private def angle (d : ℝ) : ℝ := if d < 0 then -(π / 2) else if 0 < d then π / 2 else 0

private lemma arctan_limit (d : ℝ) :
    Tendsto (fun y : ℝ ↦ arctan (d / y)) (𝓝[>] 0) (𝓝 (angle d)) := by
  rcases lt_trichotomy d 0 with h | rfl | h
  · simp only [angle, ite_eq_left h, div_eq_mul_inv]
    exact (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg h)
  · simp [angle]
  · simp only [angle, ite_eq_right h.not_gt, ite_eq_left h, div_eq_mul_inv]
    exact (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop h)

private lemma integratedJump_limit {a b : ℝ} (hab : a < b) (t : ℝ) :
    Tendsto (fun y ↦ integratedJump a b y t) (𝓝[>] 0) (𝓝 (weight a b t)) := by
  have hw : weight a b t = ↑((angle (b - t) - angle (a - t)) / π) := by
    simp only [weight_apply hab, angle, sub_neg, sub_pos]
    split_ifs <;> first | (exfalso; grind) | (push_cast; field_simp; ring)
  rw [hw]
  have h := ((arctan_limit (b - t)).sub (arctan_limit (a - t))).div_const π
  apply ((Complex.continuous_ofReal.tendsto _).comp h).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy using
    (integratedJump_apply (ne_of_gt hy) a b t).symm

private lemma pairing_limit (μ : ComplexMeasure ℝ) {a b : ℝ} (hab : a < b) :
    Tendsto (fun y ↦ complexIntegral μ (integratedJump a b y)) (𝓝[>] 0)
      (𝓝 (complexIntegral μ (weight a b))) := by
  refine tends_pairing μ _ _ ?_ (integratedJump_limit hab)
  intro y hy t
  rw [integratedJump_apply hy.ne', Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos pi_pos, div_le_one pi_pos, abs_le]
  constructor <;> linarith [arctan_lt_pi_div_two ((a - t) / y),
    arctan_lt_pi_div_two ((b - t) / y), neg_pi_div_two_lt_arctan ((a - t) / y),
    neg_pi_div_two_lt_arctan ((b - t) / y)]

private lemma pairing_jump (μ : ComplexMeasure ℝ) (a b : ℝ) {y : ℝ} (hy : y ≠ 0) :
    complexIntegral μ (integratedJump a b y) =
      (2 * (π : ℂ) * Complex.I)⁻¹ * ∫ x in a..b,
        stieltjesTransform μ (x + y * Complex.I) - stieltjesTransform μ (x - y * Complex.I) := by
  have : CompleteSpace ↥kernelSpace := (isClosed_boundedMeasurableFunctions ℝ).completeSpace_coe
  let L : ↥kernelSpace →L[ℂ] ℂ := complexIntegralCLM μ
  change (complexIntegralCLM μ) ((2 * (π : ℂ) * Complex.I)⁻¹ • ∫ x in a..b, jump y x) = _
  rw [map_smul, smul_eq_mul]
  congr 1
  change L (∫ x in a..b, jump y x) = _
  rw [← L.intervalIntegral_comp_comm (jump_integrable hy a b)]
  apply intervalIntegral.integral_congr
  intro x _
  exact map_sub (complexIntegralCLM μ) (stieltjesKernel (x + y * Complex.I))
    (stieltjesKernel (x - y * Complex.I))

private lemma weight_limit (μ : ComplexMeasure ℝ) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun y ↦ complexIntegral μ (weight (a - y) (b + y))) (𝓝[>] 0) (𝓝 (μ (Icc a b))) := by
  rw [← complexIntegral_indicator μ _ measurableSet_Icc]
  apply tends_pairing
  · intro y hy t
    rw [weight_apply (by linarith)]
    split_ifs <;> norm_num
  intro t
  apply tendsto_const_nhds.congr'
  simp only [BoundedMeasurableFunction.indicator_apply, Set.indicator, mem_Icc]
  have hsep (d : ℝ) : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < d → y < d := by
    by_cases hd : 0 < d
    · simpa only [hd, true_implies] using
        eventually_nhdsWithin_of_eventually_nhds (s := Ioi 0) (eventually_lt_nhds hd)
    · simp [hd]
  filter_upwards [self_mem_nhdsWithin, hsep (a - t), hsep (t - b)] with y hy ha hb
  change 0 < y at hy
  rw [weight_apply (by linarith)]
  grind

/-- **Two-sided Stieltjes inversion for a complex measure.** Let $\mu$ be a complex Borel measure
of finite total variation on $\mathbb R$, and let $F_\mu(z)=\int (t-z)^{-1}\,d\mu(t)$ for
nonreal $z$. For all real $a<b$,

$$
\lim_{y\downarrow 0}\frac{1}{2\pi i}\int_a^b (F_\mu(x+iy)-F_\mu(x-iy))\,dx
= \mu((a,b)) + \tfrac12\mu(\{a\}) + \tfrac12\mu(\{b\}).
$$

If another such measure has the same limits for all these intervals, it equals $\mu$.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics*, second edition, AMS, 2014
(§3.4, Problem 3.29, p. 128) (not read; unverified)][teschl2014mathematical]. The proof is
provided here. -/
public theorem two_sided_stieltjes_inversion (μ : ComplexMeasure ℝ) :
    let J (ν : ComplexMeasure ℝ) (a b y : ℝ) :=
      (2 * (π : ℂ) * Complex.I)⁻¹ * ∫ x in a..b,
        stieltjesTransform ν (x + y * Complex.I) - stieltjesTransform ν (x - y * Complex.I)
    (∀ a b : ℝ, a < b → Tendsto (J μ a b) (𝓝[>] 0)
      (𝓝 (μ (Ioo a b) + 1 / 2 * μ {a} + 1 / 2 * μ {b}))) ∧
    ∀ ν : ComplexMeasure ℝ, (∀ a b : ℝ, a < b → ∃ c : ℂ,
      Tendsto (J μ a b) (𝓝[>] 0) (𝓝 c) ∧ Tendsto (J ν a b) (𝓝[>] 0) (𝓝 c)) → μ = ν := by
  intro J
  have hinv (ν : ComplexMeasure ℝ) {a b : ℝ} (hab : a < b) :
      Tendsto (J ν a b) (𝓝[>] 0) (𝓝 (complexIntegral ν (weight a b))) := by
    apply (pairing_limit ν hab).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy using pairing_jump ν a b (ne_of_gt hy)
  constructor
  · intro a b hab
    simpa only [weight, complexIntegral_add, complexIntegral_indicator,
      complexIntegral_indicatorConst] using hinv μ hab
  intro ν hν
  apply VectorMeasure.ext_of_Icc
  intro a b hab
  apply tendsto_nhds_unique_of_eventuallyEq (weight_limit μ hab) (weight_limit ν hab)
  filter_upwards [self_mem_nhdsWithin] with y hy
  change 0 < y at hy
  have hlt : a - y < b + y := by linarith
  obtain ⟨c, hcμ, hcν⟩ := hν _ _ hlt
  exact (tendsto_nhds_unique (hinv μ hlt) hcμ).trans (tendsto_nhds_unique hcν (hinv ν hlt))

end

end MathlibExt.MeasureTheory.ComplexMeasure
