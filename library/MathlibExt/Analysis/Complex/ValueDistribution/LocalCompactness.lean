/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.UniformSpace.HeineCantor

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Compactness in the space of locally integrable functions on the plane

A family of locally integrable functions on `ℂ` that is bounded in `L¹` on every disc, and uniformly
close there to its averages against continuous kernels of compact support, converges along every
ultrafilter to a locally integrable function, in `L¹` on every disc.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology

namespace ValueDistribution

/-- The mean of `φ` about `c` against the kernel `κ`. -/
noncomputable def kernelMean (κ φ : ℂ → ℝ) (c : ℂ) : ℝ := ∫ t, κ t * φ (c + t)

theorem kernelMean_eq (κ φ : ℂ → ℝ) (c : ℂ) : kernelMean κ φ c = ∫ y, κ (y - c) * φ y := by
  rw [kernelMean, ← integral_add_left_eq_self (fun y ↦ κ (y - c) * φ y) c]
  simp only [add_sub_cancel_left]

-- Bound for the integral of a product with a bounded function supported in a disc.
theorem abs_integral_mul_le_of_support {a φ : ℂ → ℝ} {M R : ℝ}
    (hφ : IntegrableOn φ (closedBall 0 R)) (ha : ∀ y, |a y| ≤ M)
    (ha0 : ∀ y, y ∉ closedBall (0 : ℂ) R → a y = 0) :
    |∫ y, a y * φ y| ≤ M * ∫ y in closedBall (0 : ℂ) R, |φ y| := by
  have h1 : ∫ y, a y * φ y = ∫ y in closedBall (0 : ℂ) R, a y * φ y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by rw [ha0 y hy, zero_mul]).symm
  rw [h1, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hφ.abs.const_mul M) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (ha y) (abs_nonneg _)

theorem integrable_kernel_mul {κ φ : ℂ → ℝ} (hκ : Continuous κ) (hκs : HasCompactSupport κ)
    (hφ : LocallyIntegrable φ) : Integrable fun t ↦ κ t * φ t := by
  simpa only [smul_eq_mul] using hφ.integrable_smul_left_of_hasCompactSupport hκ hκs

theorem integrable_kernel_sub_mul {κ φ : ℂ → ℝ} (hκ : Continuous κ) (hκs : HasCompactSupport κ)
    (hφ : LocallyIntegrable φ) (c : ℂ) : Integrable fun y ↦ κ (y - c) * φ y :=
  integrable_kernel_mul (hκ.comp (continuous_sub_right c))
    (hκs.comp_homeomorph (Homeomorph.subRight c)) hφ

-- A continuous kernel of compact support is bounded and supported in a disc.
theorem exists_bound_of_hasCompactSupport {κ : ℂ → ℝ} (hκ : Continuous κ)
    (hκs : HasCompactSupport κ) :
    ∃ M ρ : ℝ, 0 ≤ M ∧ 0 ≤ ρ ∧ (∀ t, |κ t| ≤ M) ∧ ∀ t, ρ < ‖t‖ → κ t = 0 := by
  obtain ⟨M, hM⟩ := hκs.exists_bound_of_continuous hκ
  obtain ⟨ρ, hρ⟩ := hκs.isCompact.isBounded.subset_closedBall 0
  refine ⟨M, max ρ 0, (norm_nonneg _).trans (hM 0), le_max_right _ _, hM, fun t ht ↦ ?_⟩
  by_contra h
  have h1 := hρ (subset_tsupport _ h)
  rw [mem_closedBall_zero_iff] at h1
  exact absurd (h1.trans (le_max_left _ _)) (not_le.2 ht)

-- Kernel means depend continuously on the function in `L¹` of a disc.
theorem abs_kernelMean_sub_le {κ φ ψ : ℂ → ℝ} (hκ : Continuous κ) (hκs : HasCompactSupport κ)
    (hφ : LocallyIntegrable φ) (hψ : LocallyIntegrable ψ) {M ρ R : ℝ} (hM : ∀ t, |κ t| ≤ M)
    (hρ : ∀ t, ρ < ‖t‖ → κ t = 0) {c : ℂ} (hc : ‖c‖ + ρ ≤ R) :
    |kernelMean κ φ c - kernelMean κ ψ c| ≤ M * ∫ y in closedBall (0 : ℂ) R, |φ y - ψ y| := by
  rw [kernelMean_eq, kernelMean_eq, ← integral_sub (integrable_kernel_sub_mul hκ hκs hφ c)
    (integrable_kernel_sub_mul hκ hκs hψ c)]
  simp only [← mul_sub]
  refine abs_integral_mul_le_of_support (a := fun y ↦ κ (y - c)) (φ := fun y ↦ φ y - ψ y)
    ((hφ.sub hψ).integrableOn_isCompact (isCompact_closedBall _ _)) (fun y ↦ hM _) fun y hy ↦ ?_
  rw [mem_closedBall_zero_iff, not_le] at hy
  refine hρ _ ?_
  have := norm_sub_norm_le y c
  linarith

theorem abs_kernelMean_le {κ φ : ℂ → ℝ}
    (hφ : LocallyIntegrable φ) {M ρ R : ℝ} (hM : ∀ t, |κ t| ≤ M)
    (hρ : ∀ t, ρ < ‖t‖ → κ t = 0) {c : ℂ} (hc : ‖c‖ + ρ ≤ R) :
    |kernelMean κ φ c| ≤ M * ∫ y in closedBall (0 : ℂ) R, |φ y| := by
  rw [kernelMean_eq]
  refine abs_integral_mul_le_of_support (a := fun y ↦ κ (y - c))
    (hφ.integrableOn_isCompact (isCompact_closedBall _ _)) (fun y ↦ hM _) fun y hy ↦ ?_
  rw [mem_closedBall_zero_iff, not_le] at hy
  refine hρ _ ?_
  have := norm_sub_norm_le y c
  linarith

-- Kernel means are equicontinuous on bounded sets of `L¹`.
theorem exists_forall_abs_kernelMean_sub_le {κ : ℂ → ℝ} (hκ : Continuous κ)
    (hκs : HasCompactSupport κ) {ρ R : ℝ} (hρ : ∀ t, ρ < ‖t‖ → κ t = 0) {η : ℝ} (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ ∀ φ : ℂ → ℝ, LocallyIntegrable φ → ∀ c c' : ℂ, ‖c‖ + ρ ≤ R → ‖c'‖ + ρ ≤ R →
      dist c c' < δ →
        |kernelMean κ φ c - kernelMean κ φ c'| ≤ η * ∫ y in closedBall (0 : ℂ) R, |φ y| := by
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.1
    (hκs.uniformContinuous_of_continuous hκ) η hη
  refine ⟨δ, hδ, fun φ hφ c c' hc hc' hcc ↦ ?_⟩
  rw [kernelMean_eq, kernelMean_eq, ← integral_sub (integrable_kernel_sub_mul hκ hκs hφ c)
    (integrable_kernel_sub_mul hκ hκs hφ c')]
  simp only [← sub_mul]
  refine abs_integral_mul_le_of_support (a := fun y ↦ κ (y - c) - κ (y - c'))
    (hφ.integrableOn_isCompact (isCompact_closedBall _ _)) (fun y ↦ ?_) fun y hy ↦ ?_
  · have h2 : dist (κ (y - c)) (κ (y - c')) < η := h1 (by rwa [dist_sub_left])
    exact h2.le
  · rw [mem_closedBall_zero_iff, not_le] at hy
    have h2 := norm_sub_norm_le y c
    have h3 := norm_sub_norm_le y c'
    simp only [hρ (y - c) (by linarith), hρ (y - c') (by linarith), sub_zero]

theorem continuous_kernelMean {κ φ : ℂ → ℝ} (hκ : Continuous κ) (hκs : HasCompactSupport κ)
    (hφ : LocallyIntegrable φ) : Continuous (kernelMean κ φ) := by
  obtain ⟨M, ρ, -, -, -, hρ⟩ := exists_bound_of_hasCompactSupport hκ hκs
  rw [Metric.continuous_iff]
  intro c ε hε
  set I := ∫ y in closedBall (0 : ℂ) (‖c‖ + 1 + ρ), |φ y| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun y ↦ abs_nonneg _
  obtain ⟨δ, hδ, h1⟩ := exists_forall_abs_kernelMean_sub_le hκ hκs (R := ‖c‖ + 1 + ρ) hρ
    (div_pos hε (by linarith : 0 < I + 1))
  refine ⟨min δ 1, lt_min hδ one_pos, fun c' hc' ↦ ?_⟩
  have h2 : ‖c'‖ ≤ ‖c‖ + 1 := by
    have h3 := norm_sub_norm_le c' c
    rw [← dist_eq_norm] at h3
    linarith [hc'.trans_le (min_le_right _ _)]
  have h3 := h1 φ hφ c' c (by linarith) (by linarith) (hc'.trans_le (min_le_left _ _))
  rw [Real.dist_eq]
  refine h3.trans_lt ?_
  rw [← hI, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith

-- A bounded real function converges along every ultrafilter.
theorem exists_tendsto_of_eventually_abs_le {ι : Type*} (𝓤 : Ultrafilter ι) {a : ι → ℝ} {C : ℝ}
    (h : ∀ᶠ k in 𝓤, |a k| ≤ C) : ∃ x, Tendsto a 𝓤 (𝓝 x) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds' (𝓤.map a)
    (h.mono fun k hk ↦ abs_le.1 hk)
  exact ⟨x, hx⟩

theorem exists_mem_forall_setIntegral_abs_sub_le {ι : Type*} (𝓤 : Ultrafilter ι) {W : ι → ℂ → ℝ}
    (hW : ∀ k, LocallyIntegrable (W k))
    (hbd : ∀ R : ℝ, ∃ C, ∀ᶠ k in 𝓤, ∫ z in closedBall (0 : ℂ) R, |W k z| ≤ C) {R : ℝ}
    (hsm : ∀ η > 0, ∃ κ : ℂ → ℝ, Continuous κ ∧ HasCompactSupport κ ∧
      ∀ᶠ k in 𝓤, ∫ z in closedBall (0 : ℂ) R, |kernelMean κ (W k) z - W k z| ≤ η)
    {η : ℝ} (hη : 0 < η) :
    ∃ A ∈ 𝓤, ∀ k ∈ A, ∀ l ∈ A, ∫ z in closedBall (0 : ℂ) R, |W k z - W l z| < η := by
  obtain ⟨κ, hκ, hκs, hsm'⟩ := hsm (η / 4) (by positivity)
  obtain ⟨M, ρ, hM0, hρ0, hM, hρ⟩ := exists_bound_of_hasCompactSupport hκ hκs
  obtain ⟨C', hC'⟩ := hbd (R + ρ)
  set C := max C' 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  set V := volume.real (closedBall (0 : ℂ) R) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  obtain ⟨δ, hδ, h1⟩ := exists_forall_abs_kernelMean_sub_le hκ hκs (R := R + ρ) hρ
    (by positivity : 0 < η / (16 * (V + 1) * (C + 1)))
  obtain ⟨t, htR, htf, htc⟩ := (isCompact_closedBall (0 : ℂ) R).finite_cover_balls hδ
  have hlim : ∀ c ∈ t, ∃ x, Tendsto (fun k ↦ kernelMean κ (W k) c) 𝓤 (𝓝 x) := by
    intro c hc
    refine exists_tendsto_of_eventually_abs_le 𝓤 (C := M * C') ?_
    filter_upwards [hC'] with k hk
    refine (abs_kernelMean_le (hW k) hM hρ (R := R + ρ) ?_).trans
      (mul_le_mul_of_nonneg_left hk hM0)
    have := htR hc
    rw [mem_closedBall_zero_iff] at this
    linarith
  choose! G hG using hlim
  have hnear : ∀ᶠ k in 𝓤, ∀ c ∈ t, dist (kernelMean κ (W k) c) (G c) < η / (16 * (V + 1)) :=
    (eventually_all_finite htf).2 fun c hc ↦
      Metric.tendsto_nhds.1 (hG c hc) _ (by positivity)
  refine ⟨_, hsm'.and (hC'.and hnear), ?_⟩
  rintro k ⟨hk1, hk2, hk3⟩ l ⟨hl1, hl2, hl3⟩
  have hck := continuous_kernelMean hκ hκs (hW k)
  have hcl := continuous_kernelMean hκ hκs (hW l)
  have hpt : ∀ z ∈ closedBall (0 : ℂ) R,
      |kernelMean κ (W k) z - kernelMean κ (W l) z| ≤ η / (4 * (V + 1)) := by
    intro z hz
    obtain ⟨c, hct, hzc⟩ := mem_iUnion₂.1 (htc hz)
    have hcR := htR hct
    rw [mem_closedBall_zero_iff] at hz hcR
    rw [mem_ball] at hzc
    have hη' : 0 ≤ η / (16 * (V + 1) * (C + 1)) := by positivity
    have hb : η / (16 * (V + 1) * (C + 1)) * C ≤ η / (16 * (V + 1)) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ η * (16 * (V + 1)) := by positivity
      nlinarith
    have hk4 : |kernelMean κ (W k) z - kernelMean κ (W k) c| ≤ η / (16 * (V + 1)) := by
      refine (h1 _ (hW k) z c (by linarith) (by linarith) hzc).trans (le_trans ?_ hb)
      exact mul_le_mul_of_nonneg_left (hk2.trans (le_max_left _ _)) hη'
    have hl4 : |kernelMean κ (W l) z - kernelMean κ (W l) c| ≤ η / (16 * (V + 1)) := by
      refine (h1 _ (hW l) z c (by linarith) (by linarith) hzc).trans (le_trans ?_ hb)
      exact mul_le_mul_of_nonneg_left (hl2.trans (le_max_left _ _)) hη'
    have hk5 := hk3 c hct
    have hl5 := hl3 c hct
    rw [Real.dist_eq] at hk5 hl5
    have e1 : η / (4 * (V + 1)) = 4 * (η / (16 * (V + 1))) := by
      field_simp
      ring
    rw [e1]
    have hk6 := abs_le.1 hk4
    have hl6 := abs_le.1 hl4
    have hk7 := abs_lt.1 hk5
    have hl7 := abs_lt.1 hl5
    rw [abs_le]
    constructor <;> linarith [hk6.1, hk6.2, hl6.1, hl6.2, hk7.1, hk7.2, hl7.1, hl7.2]
  have hK := isCompact_closedBall (0 : ℂ) R
  have i1 : IntegrableOn (fun z ↦ |kernelMean κ (W k) z - W k z|) (closedBall 0 R) :=
    ((hck.continuousOn.integrableOn_compact hK).sub ((hW k).integrableOn_isCompact hK)).abs
  have i2 : IntegrableOn (fun z ↦ |kernelMean κ (W l) z - W l z|) (closedBall 0 R) :=
    ((hcl.continuousOn.integrableOn_compact hK).sub ((hW l).integrableOn_isCompact hK)).abs
  have i3 : IntegrableOn (fun _ : ℂ ↦ η / (4 * (V + 1))) (closedBall 0 R) :=
    integrableOn_const hK.measure_lt_top.ne
  have h2 : ∫ z in closedBall (0 : ℂ) R, |W k z - W l z| ≤
      ∫ z in closedBall (0 : ℂ) R, ((|kernelMean κ (W k) z - W k z| +
        |kernelMean κ (W l) z - W l z|) + η / (4 * (V + 1))) := by
    refine integral_mono_ae (((hW k).integrableOn_isCompact hK).sub
      ((hW l).integrableOn_isCompact hK)).abs ((i1.add i2).add i3) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    have h3 := abs_le.1 (hpt z hz)
    have h4 := abs_sub_abs_le_abs_sub (W k z - W l z) 0
    have h5 := neg_abs_le (kernelMean κ (W k) z - W k z)
    have h6 := le_abs_self (kernelMean κ (W k) z - W k z)
    have h7 := neg_abs_le (kernelMean κ (W l) z - W l z)
    have h8 := le_abs_self (kernelMean κ (W l) z - W l z)
    rw [abs_le]
    constructor <;> linarith [h3.1, h3.2]
  have i12 : IntegrableOn (fun z ↦ |kernelMean κ (W k) z - W k z| +
      |kernelMean κ (W l) z - W l z|) (closedBall 0 R) := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, setIntegral_const, smul_eq_mul] at h2
  have h3 : V * (η / (4 * (V + 1))) ≤ η / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [← hV] at h2
  linarith

-- Compactness in `L¹` of a disc, along an ultrafilter.
theorem exists_tendsto_setIntegral_abs_sub_closedBall {ι : Type*} (𝓤 : Ultrafilter ι)
    {W : ι → ℂ → ℝ} (hW : ∀ k, LocallyIntegrable (W k)) {R : ℝ}
    (hcau : ∀ η > 0, ∃ A ∈ 𝓤, ∀ k ∈ A, ∀ l ∈ A,
      ∫ z in closedBall (0 : ℂ) R, |W k z - W l z| < η) :
    ∃ w : ℂ → ℝ, Measurable w ∧ IntegrableOn w (closedBall 0 R) ∧
      Tendsto (fun k ↦ ∫ z in closedBall (0 : ℂ) R, |W k z - w z|) 𝓤 (𝓝 0) := by
  have hK := isCompact_closedBall (0 : ℂ) R
  have hi (k : ι) : Integrable (W k) (volume.restrict (closedBall 0 R)) :=
    (hW k).integrableOn_isCompact hK
  let x : ι → (ℂ →₁[volume.restrict (closedBall (0 : ℂ) R)] ℝ) := fun k ↦ (hi k).toL1 (W k)
  have hdist {f g : ℂ → ℝ} (hf : Integrable f (volume.restrict (closedBall 0 R)))
      (hg : Integrable g (volume.restrict (closedBall 0 R))) :
      dist (hf.toL1 f) (hg.toL1 g) = ∫ z in closedBall (0 : ℂ) R, |f z - g z| := by
    have h1 : Integrable (fun z ↦ |f z - g z|) (volume.restrict (closedBall (0 : ℂ) R)) :=
      (hf.sub hg).abs
    rw [dist_edist, Integrable.edist_toL1_toL1, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun z ↦ abs_nonneg _) h1.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun z ↦ ?_
    rw [edist_dist, Real.dist_eq]
  have hc : Cauchy (Filter.map x 𝓤) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun η hη ↦ ?_⟩
    obtain ⟨A, hA, h1⟩ := hcau η hη
    refine ⟨x '' A, image_mem_map hA, ?_⟩
    rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩
    rw [hdist]
    exact h1 k hk l hl
  obtain ⟨y, hy⟩ := CompleteSpace.complete hc
  have hyi : Integrable y (volume.restrict (closedBall (0 : ℂ) R)) := L1.integrable_coeFn y
  refine ⟨y, (Lp.stronglyMeasurable y).measurable, hyi, ?_⟩
  have h2 : Tendsto x 𝓤 (𝓝 y) := hy
  have h3 := (tendsto_iff_dist_tendsto_zero.1 h2)
  refine h3.congr fun k ↦ ?_
  rw [← hdist (hi k) hyi, Integrable.toL1_coeFn]

/-- **Compactness in the space of locally integrable functions.** Let `W k` be locally integrable
functions on `ℂ` and `𝓤` an ultrafilter on the index set. Suppose that for every `R` the integrals
of `|W k|` over the disc of radius `R` about `0` are bounded for almost all `k`, and that for all
`R ≥ 0` and `η > 0` there is a continuous kernel `κ` of compact support such that the mean of `W k`
against `κ` differs from `W k` by at most `η` in `L¹` of that disc, for almost all `k` ("almost all"
with respect to `𝓤`). Then the `W k` converge along `𝓤` to a locally integrable function, in `L¹` on
every disc. -/
theorem exists_tendsto_setIntegral_abs_sub {ι : Type*} (𝓤 : Ultrafilter ι) {W : ι → ℂ → ℝ}
    (hW : ∀ k, LocallyIntegrable (W k))
    (hbd : ∀ R : ℝ, ∃ C, ∀ᶠ k in 𝓤, ∫ z in closedBall (0 : ℂ) R, |W k z| ≤ C)
    (hsm : ∀ R : ℝ, 0 ≤ R → ∀ η > 0, ∃ κ : ℂ → ℝ, Continuous κ ∧ HasCompactSupport κ ∧
      ∀ᶠ k in 𝓤, ∫ z in closedBall (0 : ℂ) R, |kernelMean κ (W k) z - W k z| ≤ η) :
    ∃ w : ℂ → ℝ, Measurable w ∧ LocallyIntegrable w ∧
      ∀ R : ℝ, Tendsto (fun k ↦ ∫ z in closedBall (0 : ℂ) R, |W k z - w z|) 𝓤 (𝓝 0) := by
  have hex (n : ℕ) := exists_tendsto_setIntegral_abs_sub_closedBall 𝓤 hW (R := n)
    fun η hη ↦ exists_mem_forall_setIntegral_abs_sub_le 𝓤 hW hbd (hsm n n.cast_nonneg) hη
  choose w hwm hwi hwt using hex
  have hWi (k : ι) (R : ℝ) : IntegrableOn (W k) (closedBall 0 R) :=
    (hW k).integrableOn_isCompact (isCompact_closedBall _ _)
  -- the limits on different discs agree
  have hagree : ∀ m n : ℕ, m ≤ n → ∀ᵐ z ∂volume.restrict (closedBall (0 : ℂ) m), w m z = w n z := by
    intro m n hmn
    have hsub : closedBall (0 : ℂ) m ⊆ closedBall 0 n :=
      closedBall_subset_closedBall (by exact_mod_cast hmn)
    have hni : IntegrableOn (w n) (closedBall 0 m) := (hwi n).mono_set hsub
    have h1 : ∫ z in closedBall (0 : ℂ) m, |w m z - w n z| ≤ 0 := by
      have h2 := (hwt m).add (hwt n)
      rw [add_zero] at h2
      refine ge_of_tendsto' h2 fun k ↦ ?_
      have h3 : ∫ z in closedBall (0 : ℂ) m, |W k z - w n z| ≤
          ∫ z in closedBall (0 : ℂ) n, |W k z - w n z| :=
        setIntegral_mono_set ((hWi k n).sub (hwi n)).abs
          (Eventually.of_forall fun z ↦ abs_nonneg _) (Eventually.of_forall hsub)
      refine le_trans ?_ (add_le_add le_rfl h3)
      have i1 : IntegrableOn (fun z ↦ |W k z - w m z|) (closedBall 0 m) :=
        ((hWi k m).sub (hwi m)).abs
      have i2 : IntegrableOn (fun z ↦ |W k z - w n z|) (closedBall 0 m) :=
        ((hWi k m).sub hni).abs
      rw [← integral_add i1 i2]
      refine integral_mono ((hwi m).sub hni).abs (i1.add i2) fun z ↦ ?_
      have h4 := abs_sub_le (w m z) (W k z) (w n z)
      rwa [abs_sub_comm (w m z) (W k z)] at h4
    have h2 := (integral_eq_zero_iff_of_nonneg (fun z ↦ abs_nonneg _)
      ((hwi m).sub hni).abs).1 (le_antisymm h1 (integral_nonneg fun z ↦ abs_nonneg _))
    filter_upwards [h2] with z hz
    exact sub_eq_zero.1 (abs_eq_zero.1 hz)
  -- glue them
  let N : ℂ → ℕ := fun z ↦ ⌈‖z‖⌉₊
  have hN (z : ℂ) : z ∈ closedBall (0 : ℂ) (N z) := by
    rw [mem_closedBall_zero_iff]
    exact Nat.le_ceil _
  have hNm : Measurable N := Nat.measurable_ceil.comp measurable_norm
  have hgm : Measurable fun z ↦ w (N z) z := by
    have h1 : Measurable fun q : ℕ × ℂ ↦ w q.1 q.2 := measurable_from_prod_countable_right hwm
    exact h1.comp (hNm.prodMk measurable_id)
  have hglue (n : ℕ) : ∀ᵐ z ∂volume.restrict (closedBall (0 : ℂ) n), w (N z) z = w n z := by
    have h1 : ∀ m : ℕ, m ≤ n → ∀ᵐ z : ℂ, z ∈ closedBall (0 : ℂ) m → w m z = w n z :=
      fun m hm ↦ (ae_restrict_iff' measurableSet_closedBall).1 (hagree m n hm)
    rw [ae_restrict_iff' measurableSet_closedBall]
    have h2 : ∀ᵐ z : ℂ, ∀ m : ℕ, m ≤ n → z ∈ closedBall (0 : ℂ) m → w m z = w n z := by
      rw [ae_all_iff]
      intro m
      by_cases hm : m ≤ n
      · exact (h1 m hm).mono fun z hz _ ↦ hz
      · exact Eventually.of_forall fun z hz ↦ absurd hz hm
    filter_upwards [h2] with z hz hzn
    refine hz (N z) (Nat.ceil_le.2 ?_) (hN z)
    simpa using hzn
  have hgi (n : ℕ) : IntegrableOn (fun z ↦ w (N z) z) (closedBall 0 n) :=
    (hwi n).congr ((hglue n).mono fun z hz ↦ hz.symm)
  refine ⟨fun z ↦ w (N z) z, hgm, ?_, fun R ↦ ?_⟩
  · rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact (hgi n).mono_set (hR.trans (closedBall_subset_closedBall hn))
  · obtain ⟨n, hn⟩ := exists_nat_ge R
    have hsub : closedBall (0 : ℂ) R ⊆ closedBall 0 n := closedBall_subset_closedBall hn
    refine squeeze_zero (fun k ↦ integral_nonneg fun z ↦ abs_nonneg _) (fun k ↦ ?_) (hwt n)
    calc ∫ z in closedBall (0 : ℂ) R, |W k z - w (N z) z| ≤
          ∫ z in closedBall (0 : ℂ) n, |W k z - w (N z) z| :=
          setIntegral_mono_set ((hWi k n).sub (hgi n)).abs
            (Eventually.of_forall fun z ↦ abs_nonneg _) (Eventually.of_forall hsub)
      _ = ∫ z in closedBall (0 : ℂ) n, |W k z - w n z| := by
          refine integral_congr_ae ?_
          filter_upwards [hglue n] with z hz
          rw [hz]

end ValueDistribution
