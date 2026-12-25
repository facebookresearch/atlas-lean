/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import MathlibExt.Analysis.Complex.CauchyGreen

/-!
# Weyl's lemma for the Cauchy–Riemann operator

An integrable function on a disc in the plane whose distributional derivative `∂F/∂z̄` vanishes
is almost everywhere equal to a holomorphic function on every smaller concentric disc. This file
proves it and deduces the same result for vector fields: a field without divergence and curl, in the
sense of distributions, is almost everywhere the complex conjugate of a holomorphic function
(`Complex.exists_differentiableOn_ae_eq_conj_of_integral_inner_gradient_eq_zero`).

## Proof

Write a test function `ψ` as `∂Ψ/∂z̄`, with `Ψ` its Cauchy–Green transform, cut `Ψ` off near the
boundary of the disc, and exchange the order of integration. This represents `F` on the smaller
disc by the Cauchy transform of a function supported away from it.
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff ComplexConjugate Gradient
open MathlibExt.Analysis.Complex.HartogsWanted

namespace Complex

private lemma barDeriv_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    barDeriv (fun w ↦ f w * g w) z = f z * barDeriv g z + barDeriv f z * g z := by
  have h : fderiv ℝ (fun w ↦ f w * g w) z = f z • fderiv ℝ g z + g z • fderiv ℝ f z :=
    fderiv_fun_mul hf hg
  simp only [barDeriv, h, add_apply, smul_apply, smul_eq_mul]
  ring

-- **Weyl's lemma for the Cauchy–Riemann operator.** Let `R' < R` be real numbers and let
-- `F : ℂ → ℂ` be integrable on the open disc `B` with centre `c` and radius `R`. Suppose that
-- `∫ F * (∂ψ/∂z̄) = 0` for every smooth function `ψ : ℂ → ℂ` with compact support contained in `B`,
-- where `∂ψ/∂z̄` is `barDeriv ψ`. Then `F` is almost everywhere equal, on the open disc with centre
-- `c` and radius `R'`, to a function that is holomorphic on that smaller disc.
private theorem exists_differentiableOn_ae_eq_of_integral_mul_barDeriv_eq_zero {F : ℂ → ℂ} {c : ℂ}
    {R R' : ℝ} (hR : R' < R) (hF : IntegrableOn F (ball c R))
    (h : ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball c R →
      ∫ z, F z * barDeriv ψ z = 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball c R') ∧ ∀ᵐ z, z ∈ ball c R' → F z = H z := by
  rcases le_or_gt R' 0 with hR0 | hR0
  · exact ⟨0, differentiableOn_const 0, by simp [ball_eq_empty.mpr hR0]⟩
  -- a cutoff function
  set χ : ContDiffBump c := ⟨(2 * R' + R) / 3, (R' + 2 * R) / 3, by linarith, by linarith⟩ with hχ
  set X : ℂ → ℂ := fun z ↦ (χ z : ℂ) with hX
  have hXs : ContDiff ℝ ∞ X := ofRealCLM.contDiff.comp χ.contDiff
  have hXsupp : tsupport X ⊆ closedBall c ((R' + 2 * R) / 3) := by
    have hsupp : Function.support X = Function.support χ := by ext z; simp [hX]
    rw [tsupport, hsupp, ← tsupport, χ.tsupport_eq]
  have hXc : HasCompactSupport X :=
    (isCompact_closedBall c _).of_isClosed_subset (isClosed_tsupport X) hXsupp
  have hX1 : ∀ z ∈ ball c ((2 * R' + R) / 3), X z = 1 := fun z hz ↦ by
    simp [hX, χ.one_of_mem_closedBall (ball_subset_closedBall hz)]
  have hBcont : Continuous (barDeriv X) := by
    have := hXs.continuous_fderiv (by simp)
    unfold barDeriv
    fun_prop
  have hB0 : ∀ z ∈ ball c ((2 * R' + R) / 3), barDeriv X z = 0 := by
    intro z hz
    have : X =ᶠ[𝓝 z] fun _ ↦ 1 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hX1 y hy
    simp [barDeriv, this.fderiv_eq]
  have hBsupp : tsupport (barDeriv X) ⊆ tsupport X := by
    refine closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport X)
    by_contra hz'
    apply hz
    have : X =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [(isClosed_tsupport X).isOpen_compl.mem_nhds hz'] with y hy
        using image_eq_zero_of_notMem_tsupport hy
    simp [barDeriv, this.fderiv_eq]
  have hBc : HasCompactSupport (barDeriv X) := hXc.of_isClosed_subset (isClosed_tsupport _) hBsupp
  have hcl : closedBall c ((R' + 2 * R) / 3) ⊆ ball c R := closedBall_subset_ball (by linarith)
  -- products of `F` with continuous functions supported in the ball are integrable
  have hprod : ∀ g : ℂ → ℂ, Continuous g → HasCompactSupport g → tsupport g ⊆ ball c R →
      Integrable fun z ↦ F z * g z := by
    intro g hg hgc hgs
    obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
    have h1 : IntegrableOn (fun z ↦ F z * g z) (ball c R) :=
      Integrable.mul_bdd (c := C) hF hg.aestronglyMeasurable (Eventually.of_forall hC)
    refine (integrableOn_iff_integrable_of_support_subset fun z hz ↦ ?_).mp h1
    exact hgs (subset_tsupport g fun h0 ↦ hz (by simp [h0]))
  set k : ℂ → ℂ := fun z ↦ F z * barDeriv X z with hk
  have hkint : Integrable k := hprod _ hBcont hBc (hBsupp.trans (hXsupp.trans hcl))
  have hk0 : ∀ z ∈ ball c ((2 * R' + R) / 3), k z = 0 := fun z hz ↦ by simp [hk, hB0 z hz]
  set δ : ℝ := (R - R') / 3 with hδ
  have hδ0 : 0 < δ := by simp only [hδ]; linarith
  have hfar : ∀ w ∈ ball c R', ∀ z, k z ≠ 0 → δ ≤ ‖w - z‖ := by
    intro w hw z hz
    have hz' : z ∉ ball c ((2 * R' + R) / 3) := fun hz' ↦ hz (hk0 z hz')
    rw [mem_ball, dist_eq_norm] at hw hz'
    have : ‖z - c‖ ≤ ‖w - z‖ + ‖w - c‖ := by
      calc ‖z - c‖ = ‖(w - c) - (w - z)‖ := by congr 1; ring
        _ ≤ ‖w - c‖ + ‖w - z‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    simp only [hδ]
    linarith
  set H : ℂ → ℂ := fun w ↦ (Real.pi : ℂ)⁻¹ * ∫ z, k z / (w - z) with hH
  -- `H` is holomorphic
  have hHd : DifferentiableOn ℂ H (ball c R') := by
    intro w hw
    have hmeas : ∀ y : ℂ, AEStronglyMeasurable (fun z ↦ k z / (y - z)) volume := fun y ↦
      (hkint.aestronglyMeasurable.aemeasurable.div
        (measurable_const.sub measurable_id).aemeasurable).aestronglyMeasurable
    have hbd : ∀ y ∈ ball c R', ∀ z, ‖k z / (y - z)‖ ≤ δ⁻¹ * ‖k z‖ := by
      intro y hy z
      by_cases hz : k z = 0
      · simp [hz]
      · rw [norm_div, div_eq_inv_mul]
        gcongr
        exact hfar y hy z hz
    have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℂ)
      (F := fun y z ↦ k z / (y - z)) (F' := fun y z ↦ -(k z / (y - z) ^ 2)) (x₀ := w)
      (s := ball c R') (bound := fun z ↦ δ⁻¹ ^ 2 * ‖k z‖) (isOpen_ball.mem_nhds hw)
      (Eventually.of_forall hmeas)
      ((hkint.norm.const_mul δ⁻¹).mono' (hmeas w) (Eventually.of_forall (hbd w hw)))
      ((hkint.aestronglyMeasurable.aemeasurable.div
        ((measurable_const.sub measurable_id).pow_const 2).aemeasurable).neg.aestronglyMeasurable)
      (Eventually.of_forall fun z y hy ↦ by
        by_cases hz : k z = 0
        · simp [hz]
        · rw [norm_neg, norm_div, div_eq_inv_mul, norm_pow, inv_pow]
          gcongr
          exact hfar y hy z hz)
      (hkint.norm.const_mul _)
      (Eventually.of_forall fun z y hy ↦ by
        by_cases hz : k z = 0
        · simpa [hz] using hasDerivAt_const y (0 : ℂ)
        · have hne : y - z ≠ 0 := norm_pos_iff.mp (hδ0.trans_le (hfar y hy z hz))
          have := ((hasDerivAt_id y).sub_const z).fun_inv hne |>.const_mul (k z)
          simpa [div_eq_mul_inv] using this)
    exact (this.2.differentiableAt.const_mul _).differentiableWithinAt
  refine ⟨H, hHd, ?_⟩
  have hsub : ball c R' ⊆ ball c R := ball_subset_ball hR.le
  have hlast : ∀ᵐ z, z ∈ ball c R' → (F z - H z) = 0 := by
    refine isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hF.mono_set hsub).locallyIntegrableOn.sub
        (hHd.continuousOn.locallyIntegrableOn isOpen_ball.measurableSet)) ?_
    intro g hg hgc hgs
    set ψ : ℂ → ℂ := fun z ↦ (g z : ℂ) with hψ
    have hψs : ContDiff ℝ ∞ ψ := ofRealCLM.contDiff.comp hg
    have hψsupp : tsupport ψ ⊆ ball c R' := by
      have hsupp : Function.support ψ = Function.support g := by ext z; simp [hψ]
      rwa [tsupport, hsupp, ← tsupport]
    have hψc : HasCompactSupport ψ := hgc.comp_left ofReal_zero
    set Ψ := cauchyGreenTransform ψ with hΨ
    have hΨs : ContDiff ℝ ∞ Ψ := contDiff_cauchyGreenTransform (n := ⊤) hψc hψs
    have hXg : ∀ z, X z * ψ z = ψ z := by
      intro z
      by_cases hz : z ∈ tsupport ψ
      · rw [hX1 z (ball_subset_ball (by linarith) (hψsupp hz)), one_mul]
      · simp [image_eq_zero_of_notMem_tsupport hz]
    have hTs : tsupport (fun z ↦ X z * Ψ z) ⊆ ball c R :=
      (tsupport_mul_subset_left).trans (hXsupp.trans hcl)
    have h0 := h (fun z ↦ X z * Ψ z) (hXs.mul hΨs) hXc.mul_right hTs
    have hbar : ∀ z, barDeriv (fun z ↦ X z * Ψ z) z = ψ z + barDeriv X z * Ψ z := by
      intro z
      rw [barDeriv_mul (hXs.differentiable (by simp) z) (hΨs.differentiable (by simp) z), hΨ,
        barDeriv_cauchyGreenTransform hψc (hψs.of_le (by simp)), hXg]
    have hi1 : Integrable fun z ↦ F z * ψ z := hprod ψ hψs.continuous hψc (hψsupp.trans hsub)
    have hi2 : Integrable fun z ↦ F z * (barDeriv X z * Ψ z) :=
      hprod _ (hBcont.mul hΨs.continuous) hBc.mul_right
        ((tsupport_mul_subset_left).trans (hBsupp.trans (hXsupp.trans hcl)))
    simp_rw [hbar, mul_add] at h0
    rw [integral_add hi1 hi2] at h0
    -- Fubini
    have hψint : Integrable ψ := hψs.continuous.integrable_of_hasCompactSupport hψc
    have hfub : ∫ z, F z * (barDeriv X z * Ψ z) = - ∫ w, ψ w * H w := by
      have hI : Integrable (Function.uncurry fun z w ↦
          (Real.pi : ℂ)⁻¹ * (k z * (ψ w / (z - w)))) (volume.prod volume) := by
        have hb : Integrable (fun p : ℂ × ℂ ↦ (Real.pi⁻¹ * δ⁻¹) * (‖k p.1‖ * ‖ψ p.2‖))
            (volume.prod volume) := (hkint.norm.mul_prod hψint.norm).const_mul _
        refine hb.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
        · refine AEStronglyMeasurable.const_mul (AEStronglyMeasurable.mul
            hkint.aestronglyMeasurable.comp_fst ?_) _
          exact ((hψs.continuous.measurable.comp measurable_snd).div
            (measurable_fst.sub measurable_snd)).aestronglyMeasurable
        · obtain ⟨z, w⟩ := p
          simp only [Function.uncurry_apply_pair, norm_mul, norm_inv, norm_real, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos, norm_div]
          by_cases hz : k z = 0
          · simp [hz]
          by_cases hw : ψ w = 0
          · simp [hw]
          have := hfar w (hψsupp (subset_tsupport ψ hw)) z hz
          rw [norm_sub_rev] at this
          rw [mul_assoc, div_eq_inv_mul]
          have hinv : ‖z - w‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ0 this
          calc Real.pi⁻¹ * (‖k z‖ * (‖z - w‖⁻¹ * ‖ψ w‖))
              ≤ Real.pi⁻¹ * (‖k z‖ * (δ⁻¹ * ‖ψ w‖)) := by gcongr
            _ = _ := by ring
      calc ∫ z, F z * (barDeriv X z * Ψ z)
          = ∫ z, ∫ w, (Real.pi : ℂ)⁻¹ * (k z * (ψ w / (z - w))) := by
            refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
            simp only [hΨ, cauchyGreenTransform_apply', integral_const_mul, hk]
            ring
        _ = ∫ w, ∫ z, (Real.pi : ℂ)⁻¹ * (k z * (ψ w / (z - w))) := integral_integral_swap hI
        _ = ∫ w, -(ψ w * H w) := by
            refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
            have e1 : -(ψ w * H w) = (Real.pi : ℂ)⁻¹ * (-ψ w * ∫ z, k z / (w - z)) := by
              simp only [hH]; ring
            simp only [e1]
            rw [← integral_const_mul (-ψ w), ← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
            simp only
            rw [← neg_sub w z, div_neg]
            ring
        _ = _ := integral_neg _
    have hi3 : Integrable fun w ↦ ψ w * H w := by
      have hcont : Continuous fun w ↦ ψ w * H w := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hz : z ∈ tsupport ψ
        · exact hψs.continuous.continuousAt.mul
            (hHd.continuousOn.continuousAt (isOpen_ball.mem_nhds (hψsupp hz)))
        · have : (fun z ↦ ψ z * H z) =ᶠ[𝓝 z] fun _ ↦ 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with y hy
            simp [image_eq_zero_of_notMem_tsupport hy]
          exact continuousAt_const.congr this.symm
      exact hcont.integrable_of_hasCompactSupport hψc.mul_right
    have : ∀ z, g z • (F z - H z) = F z * ψ z - ψ z * H z := fun z ↦ by
      simp only [hψ, real_smul]; ring
    simp_rw [this]
    rw [integral_sub hi1 hi3, ← h0, hfub]
    ring
  filter_upwards [hlast] with z hz hzb using sub_eq_zero.mp (hz hzb)

/-- The conjugate Wirtinger derivative of `ψ` in terms of the gradients of its two components. -/
private lemma barDeriv_eq_gradient_add {ψ : ℂ → ℂ} {z : ℂ} (hψ : DifferentiableAt ℝ ψ z) :
    barDeriv ψ z =
      (2 : ℂ)⁻¹ * (∇ (fun w ↦ (ψ w).re) z + I * ∇ (fun w ↦ (ψ w).im) z) := by
  have hg : ∀ f : ℂ → ℝ, ∇ f z = (fderiv ℝ f z 1 : ℂ) + I * (fderiv ℝ f z I) := by
    intro f
    rw [← inner_gradient_left (𝕜 := ℝ), ← inner_gradient_left (𝕜 := ℝ), Complex.inner,
      Complex.inner]
    apply Complex.ext <;> simp
  have h1 : fderiv ℝ (fun w ↦ (ψ w).re) z = reCLM.comp (fderiv ℝ ψ z) :=
    (reCLM.hasFDerivAt.comp z hψ.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun w ↦ (ψ w).im) z = imCLM.comp (fderiv ℝ ψ z) :=
    (imCLM.hasFDerivAt.comp z hψ.hasFDerivAt).fderiv
  rw [barDeriv, hg, hg, h1, h2]
  apply Complex.ext
  · simp
  · simp
    ring

private lemma tsupport_gradient_subset (f : ℂ → ℝ) : tsupport (∇ f) ⊆ tsupport f := by
  refine closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport f)
  by_contra hz'
  refine hz ?_
  rw [gradient, fderiv_of_notMem_tsupport ℝ hz', map_zero]

/-- **Weyl's lemma for vector fields on a disc.** Let `R' < R` be real numbers and let `F : ℂ → ℂ`
be integrable on the open disc `B` with centre `c` and radius `R`. Suppose that for every smooth
function `ψ : ℂ → ℝ` with compact support contained in `B` the integrals over `B` of `⟪F, ∇ ψ⟫` and
of `⟪F, i ∇ ψ⟫` vanish, where `⟪v, w⟫ = Re (conj v * w)`; that is, `F` has no divergence and no curl
in the sense of distributions. Then `F` is almost everywhere equal, on the open disc with centre `c`
and radius `R'`, to the complex conjugate of a function that is holomorphic on that smaller disc. -/
theorem exists_differentiableOn_ae_eq_conj_of_integral_inner_gradient_eq_zero {F : ℂ → ℂ} {c : ℂ}
    {R R' : ℝ} (hR : R' < R) (hF : IntegrableOn F (ball c R))
    (h₁ : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball c R →
      ∫ z in ball c R, inner ℝ (F z) (∇ ψ z) = 0)
    (h₂ : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball c R →
      ∫ z in ball c R, inner ℝ (F z) (I * ∇ ψ z) = 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball c R') ∧ ∀ᵐ z, z ∈ ball c R' → F z = conj (H z) := by
  have hF' : IntegrableOn (fun z ↦ conj (F z)) (ball c R) := conjCLE.integrable_comp_iff.mpr hF
  -- the two hypotheses say that `∫ conj F * ∇ ψ = 0`
  have key : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball c R →
      IntegrableOn (fun z ↦ conj (F z) * ∇ ψ z) (ball c R) ∧
        ∫ z in ball c R, conj (F z) * ∇ ψ z = 0 := by
    intro ψ hψ hc hs
    have hcont : Continuous (∇ ψ) :=
      (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp (hψ.continuous_fderiv (by simp))
    have hcs : HasCompactSupport (∇ ψ) :=
      hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_gradient_subset ψ)
    obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hcont
    have hi : IntegrableOn (fun z ↦ conj (F z) * ∇ ψ z) (ball c R) :=
      Integrable.mul_bdd (c := C) hF' hcont.aestronglyMeasurable (Eventually.of_forall hC)
    refine ⟨hi, Complex.ext ?_ ?_⟩
    · rw [← reCLM_apply, ← reCLM.integral_comp_comm hi]
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)) (h₁ ψ hψ hc hs)
      simp only [Complex.inner, mul_comm, reCLM_apply]
    · rw [← imCLM_apply, ← imCLM.integral_comp_comm hi, zero_im, ← neg_eq_zero, ← integral_neg]
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)) (h₂ ψ hψ hc hs)
      simp [Complex.inner]
      ring
  have hbar : ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball c R →
      ∫ z, conj (F z) * barDeriv ψ z = 0 := by
    intro ψ hψ hc hs
    have hs₁ : tsupport (fun w ↦ (ψ w).re) ⊆ tsupport ψ :=
      closure_mono fun z hz h0 ↦ hz (by simp [h0])
    have hs₂ : tsupport (fun w ↦ (ψ w).im) ⊆ tsupport ψ :=
      closure_mono fun z hz h0 ↦ hz (by simp [h0])
    obtain ⟨hi₁, e₁⟩ := key (fun w ↦ (ψ w).re) (reCLM.contDiff.comp hψ)
      (hc.of_isClosed_subset (isClosed_tsupport _) hs₁) (hs₁.trans hs)
    obtain ⟨hi₂, e₂⟩ := key (fun w ↦ (ψ w).im) (imCLM.contDiff.comp hψ)
      (hc.of_isClosed_subset (isClosed_tsupport _) hs₂) (hs₂.trans hs)
    have hpt : ∀ z, conj (F z) * barDeriv ψ z = (2 : ℂ)⁻¹ * (conj (F z) * ∇ (fun w ↦ (ψ w).re) z) +
        (2 : ℂ)⁻¹ * I * (conj (F z) * ∇ (fun w ↦ (ψ w).im) z) := by
      intro z
      rw [barDeriv_eq_gradient_add (hψ.differentiable (by simp) z)]
      ring
    have hsupp : ∀ z, z ∉ ball c R → conj (F z) * barDeriv ψ z = 0 := by
      intro z hz
      have h₁ := fun h ↦ hz (hs (hs₁ (tsupport_gradient_subset _ h)))
      have h₂ := fun h ↦ hz (hs (hs₂ (tsupport_gradient_subset _ h)))
      rw [hpt, image_eq_zero_of_notMem_tsupport h₁, image_eq_zero_of_notMem_tsupport h₂]
      simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    simp_rw [hpt]
    rw [integral_add (hi₁.const_mul _) (hi₂.const_mul _), integral_const_mul, integral_const_mul,
      e₁, e₂]
    simp
  obtain ⟨H, hH, hHF⟩ := exists_differentiableOn_ae_eq_of_integral_mul_barDeriv_eq_zero hR hF' hbar
  refine ⟨H, hH, ?_⟩
  filter_upwards [hHF] with z hz hzb
  rw [← hz hzb, conj_conj]

end Complex
