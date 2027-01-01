/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint.Interpolation
import MathlibExt.MeasureTheory.Integral.YoungConvolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Spatial derivatives of the nonlocal adjoint weight

Cutting a locally integrable kernel down to the compact set of possible differences
permits the use of Young's inequality. The weak derivative identity is obtained by
translating the test function, not by differentiating the truncated kernel. A cutoff
and smooth graph approximation give the scalar chain rule. Together these identify the
weak gradient of the adjoint weight on smooth tests.
-/

open MeasureTheory Filter Set Topology Function
open scoped RealInnerProductSpace ContDiff Convolution ENNReal
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy

namespace Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint

noncomputable section

variable {N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin N)
variable {Ω : Set (EuclideanSpace ℝ (Fin N))} {u J : EuclideanSpace ℝ (Fin N) → ℝ}
local notation "ν" => volume.restrict Ω

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : EuclideanSpace ℝ (Fin N) → E}

omit [NormedSpace ℝ E] in
private lemma kernel_cut (hb : Bornology.IsBounded Ω) (hk : LocallyIntegrable K) :
    ∃ g : X → E, Integrable g ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, g (x - y) = K (x - y) := by
  let s := (fun z : X × X => z.1 - z.2) '' (closure Ω ×ˢ closure Ω)
  have h : IsCompact s := (hb.isCompact_closure.prod hb.isCompact_closure).image
    (continuous_fst.sub continuous_snd)
  refine ⟨s.indicator K, (integrable_indicator_iff h.measurableSet).mpr
    (hk.integrableOn_isCompact h), fun x hx y hy => indicator_of_mem ?_ _⟩
  exact ⟨(x, y), ⟨subset_closure hx, subset_closure hy⟩, rfl⟩

/-- For a locally integrable kernel on the whole space and an integrable scalar field on
an open bounded set, the convolution integrand is integrable on the product of that set
with itself. -/
public theorem kernel_integrable (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hk : LocallyIntegrable K) (hu : Integrable u ν) :
    Integrable (fun z : X × X => u z.2 • K (z.1 - z.2)) ((ν).prod ν) := by
  obtain ⟨g, hg, he⟩ := kernel_cut hb hk
  have hi := hu.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hg
  refine (hi.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).congr ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (ho.measurableSet.prod ho.measurableSet)] with z hz
  change u z.2 • g (z.1 - z.2) = _
  rw [he _ hz.1 _ hz.2]

/-- On a bounded open set the displayed Bochner integral has a uniform `L²` bound for a
locally integrable kernel and scalar `L²` input, by `YoungConvolution.eLpNorm_convolution_le`
on the norms of the extended fields. It gives convolution for complete real normed targets.
For incomplete targets the integral is zero by convention. -/
public theorem kernel_bound [IsFiniteMeasure ν] (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hk : LocallyIntegrable K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X → ℝ, MemLp u 2 ν →
      MemLp (fun x => ∫ y in Ω, u y • K (x - y)) 2 ν ∧
      lpNorm (fun x => ∫ y in Ω, u y • K (x - y)) 2 ν ≤ C * lpNorm u 2 ν := by
  obtain ⟨g, hg, he⟩ := kernel_cut hb hk
  refine ⟨lpNorm g 1 volume, lpNorm_nonneg, fun u hu => ?_⟩
  have hi := kernel_integrable ho hb hk (hu.integrable (by norm_num))
  let f : X → ℝ := Ω.indicator (fun y => ‖u y‖)
  let h : X → ℝ := fun z => ‖g z‖
  have hf : MemLp f 2 :=
    (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hu.norm
  have hm : MemLp h 1 := memLp_one_iff_integrable.mpr hg.norm
  have hbound := YoungConvolution.eLpNorm_convolution_le hf.aestronglyMeasurable
    hm.aestronglyMeasurable (p := 2) (q := 1) (r := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at hbound
  let F (x : X) := ∫ y in Ω, u y • K (x - y)
  have hle : eLpNorm F 2 ν ≤ eLpNorm g 1 volume * eLpNorm u 2 ν := by
    refine le_trans ?_ (hbound.trans ?_)
    · refine le_trans ?_ (eLpNorm_restrict_le _ _ _ Ω)
      apply eLpNorm_mono_ae_real hi.integral_prod_left.aestronglyMeasurable
      filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      rw [MeasureTheory.convolution_def]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      rw [← integral_indicator ho.measurableSet]
      apply integral_congr_ae
      filter_upwards with y
      change Ω.indicator (fun y => ‖u y • K (x - y)‖) y = f y * h (x - y)
      by_cases hy : y ∈ Ω
      · simp [f, h, hy, he x hx y hy, norm_smul]
      · simp [f, hy]
    · unfold f h
      rw [eLpNorm_indicator_eq_eLpNorm_restrict ho.measurableSet.nullMeasurableSet,
        eLpNorm_norm u hu.aestronglyMeasurable, eLpNorm_norm g hg.aestronglyMeasurable, mul_comm]
  have hfin := ENNReal.mul_ne_top (memLp_one_iff_integrable.mpr hg).eLpNorm_ne_top hu.eLpNorm_ne_top
  refine ⟨hle.trans_lt (lt_top_iff_ne_top.mpr hfin), ?_⟩
  simpa only [ENNReal.toReal_mul, toReal_eLpNorm] using ENNReal.toReal_mono hfin hle

end Kernel

variable {D : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}

private lemma translated_kernel (hJ : IsWeakGradientOn univ J D) (y : X)
    {ψ : X → ℝ} (hp : IsTestFunction ψ) (hs : tsupport ψ ⊆ Ω) (v : X) :
    ∫ x in Ω, J (x - y) * fderiv ℝ ψ x v = -∫ x in Ω, ⟪D (x - y), v⟫ * ψ x := by
  let e := Homeomorph.addRight y
  have hψ : IsTestFunction (fun z => ψ (z + y)) :=
    ⟨hp.1.comp (contDiff_id.add contDiff_const), hp.2.comp_homeomorph e⟩
  have ht := hJ.2.2 _ hψ (subset_univ _) v
  simp only [Measure.restrict_univ, fderiv_comp_add_right] at ht
  have hout (x : X) (hx : x ∉ Ω) : ψ x = 0 ∧ fderiv ℝ ψ x = 0 := by
    have h : x ∉ tsupport ψ := fun hx' => hx (hs hx')
    exact ⟨image_eq_zero_of_notMem_tsupport h, by_contra fun he => h (support_fderiv_subset ℝ he)⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [(hout x hx).2],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [(hout x hx).1],
    ← integral_add_right_eq_self (fun x => J (x - y) * fderiv ℝ ψ x v) y,
    ← integral_add_right_eq_self (fun x => ⟪D (x - y), v⟫ * ψ x) y]
  simpa only [add_sub_cancel_right] using ht

/-- On an open bounded set the weak gradient of the convolution of a full-space weakly
differentiable kernel with an integrable scalar field is the convolution of the kernel's
weak gradient with that field. -/
public theorem weak_convolution (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hJ : IsWeakGradientOn univ J D) (hu : Integrable u ν) :
    IsWeakGradientOn Ω (fun x => ∫ y in Ω, J (x - y) * u y)
      (fun x => ∫ y in Ω, u y • D (x - y)) := by
  have hi := kernel_integrable ho hb (locallyIntegrableOn_univ.mp hJ.1) hu
  have hj := kernel_integrable ho hb (locallyIntegrableOn_univ.mp hJ.2.1) hu
  simp only [smul_eq_mul, mul_comm (u _)] at hi
  refine ⟨IntegrableOn.locallyIntegrableOn hi.integral_prod_left,
    IntegrableOn.locallyIntegrableOn hj.integral_prod_left, ?_⟩
  intro ψ hp hs v
  let d (x : X) := fderiv ℝ ψ x v
  have hd : Continuous d := (hp.1.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨A, hA⟩ := (hp.2.fderiv_apply (𝕜 := ℝ) v).exists_bound_of_continuous hd
  obtain ⟨B, hB⟩ := hp.2.exists_bound_of_continuous hp.1.continuous
  let L (x y : X) := J (x - y) * u y * d x
  let R (x y : X) := ⟪v, u y • D (x - y)⟫ * ψ x
  have hL : Integrable (uncurry L) ((ν).prod ν) :=
    hi.mul_bdd (c := A) (hd.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => hA z.1)
  have hR : Integrable (uncurry R) ((ν).prod ν) :=
    (hj.const_inner (𝕜 := ℝ) v).mul_bdd (c := B)
      (hp.1.continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => hB z.1)
  have he (y : X) : ∫ x in Ω, L x y = -∫ x in Ω, R x y := by
    have hl (x : X) : L x y = u y * (J (x - y) * d x) := by unfold L; ring
    have hr (x : X) : R x y = u y * (⟪D (x - y), v⟫ * ψ x) := by
      unfold R
      rw [real_inner_smul_right, real_inner_comm, mul_assoc]
    simp_rw [hl, hr, integral_const_mul, d, translated_kernel hJ y hp hs v, mul_neg]
  have h₁ : (∫ x in Ω, (∫ y in Ω, J (x - y) * u y) * fderiv ℝ ψ x v) =
      ∫ x in Ω, ∫ y in Ω, L x y := by simp only [L, d, integral_mul_const]
  have h₂ : (∫ x in Ω, ⟪∫ y in Ω, u y • D (x - y), v⟫ * ψ x) =
      ∫ x in Ω, ∫ y in Ω, R x y := by
    apply integral_congr_ae
    filter_upwards [hj.prod_right_ae] with x hx
    simp only [R, integral_mul_const]
    rw [real_inner_comm, ← integral_inner hx]
  rw [h₁, h₂, integral_integral_swap hL, integral_integral_swap hR]
  simp_rw [he, integral_neg]

private lemma bounded_l2_limit {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℕ → α → E} {b : α → E} (ha : ∀ n, MemLp (a n) 2 μ) (hb : MemLp b 2 μ)
    {C : ℝ} (hC : ∀ n, ∀ᵐ x ∂μ, ‖a n x‖ ≤ C) (hB : ∀ᵐ x ∂μ, ‖b x‖ ≤ C)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (b x))) :
    Tendsto (fun n => (ha n).toLp _) atTop (𝓝 (hb.toLp _)) := by
  have hl : Tendsto (fun n => ∫ x, ‖a n x - b x‖ ^ 2 ∂μ) atTop (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ : α => (C + C) ^ 2)
      (fun n => ((ha n).sub hb).aestronglyMeasurable.norm.pow 2) (integrable_const _)
    · intro n
      filter_upwards [hC n, hB] with x h₁ h₂
      change ‖‖a n x - b x‖ ^ 2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) _
    · filter_upwards [ht] with x hx
      simpa using ((hx.sub (tendsto_const_nhds (x := b x))).norm.pow 2)
  have he (n : ℕ) : ‖(ha n).toLp _ - hb.toLp _‖ ^ 2 = ∫ x, ‖a n x - b x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((ha n).toLp _) (hb.toLp _), (ha n).coeFn_toLp,
      hb.coeFn_toLp] with x hx hy hz
    rw [hx, Pi.sub_apply, hy, hz, real_inner_self_eq_norm_sq]
  simp_rw [← he, integral_zero] at hl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp hl

private lemma chain_pairing [IsFiniteMeasure ν] {ψ : X → ℝ} (hψ : IsTestFunction ψ)
    (v : X) {g : ℝ → ℝ} (hg : Continuous g) (hg' : HasCompactSupport g)
    {f : ℕ → X → ℝ} (hf : ∀ n, IsTestFunction (f n)) (hu : MemLp u 2 ν)
    (ht : ∀ᵐ x ∂ν, Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    {p : ℕ → Lp X 2 ν} {q : Lp X 2 ν} (hp : Tendsto p atTop (𝓝 q))
    (he : ∀ n, (p n : X → X) =ᵐ[ν] gradient (f n)) (hq : (q : X → X) =ᵐ[ν] D) :
    Tendsto (fun n => ∫ x in Ω, ⟪g (f n x) • gradient (f n) x, v⟫ * ψ x) atTop
      (𝓝 (∫ x in Ω, ⟪g (u x) • D x, v⟫ * ψ x)) := by
  let A (r : X → ℝ) (x : X) := (g (r x) * ψ x) • v
  obtain ⟨B, hB⟩ := hg'.exists_bound_of_continuous hg
  obtain ⟨C, hC⟩ := hψ.2.exists_bound_of_continuous hψ.1.continuous
  have hb (r : X → ℝ) (x : X) : ‖A r x‖ ≤ B * C * ‖v‖ := by
    unfold A
    rw [norm_smul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hB _) (hC x) (norm_nonneg _) ((norm_nonneg _).trans (hB (r x)))) (norm_nonneg _)
  have hA (r : X → ℝ) (hr : AEStronglyMeasurable r ν) : MemLp (A r) 2 ν :=
    MemLp.of_bound (((hg.comp_aestronglyMeasurable hr).mul
      hψ.1.continuous.aestronglyMeasurable).smul_const v) _ (Eventually.of_forall (hb r))
  have hn (n : ℕ) := hA _ (hf n).1.continuous.aestronglyMeasurable
  have hm := hA u hu.aestronglyMeasurable
  have hlim : Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hm.toLp _)) := by
    refine bounded_l2_limit hn hm (fun n => Eventually.of_forall (hb _))
      (Eventually.of_forall (hb _)) ?_
    filter_upwards [ht] with x hx
    exact (((hg.tendsto _).comp hx).mul_const (ψ x)).smul_const v
  have hinner (t : Lp X 2 ν) (r : X → ℝ) (a : X → X) (hr : MemLp (A r) 2 ν)
      (ha : (t : X → X) =ᵐ[ν] a) :
      ⟪t, hr.toLp _⟫ = ∫ x in Ω, ⟪g (r x) • a x, v⟫ * ψ x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr.coeFn_toLp, ha] with x hx hy
    simp only [hx, hy, A, real_inner_smul_right, real_inner_smul_left]
    ring
  have H := hp.inner (𝕜 := ℝ) hlim
  simp_rw [hinner _ _ _ hm hq, fun n => hinner _ _ _ (hn n) (he n)] at H
  exact H

set_option maxHeartbeats 700000 in
-- Tracking the two representatives through the graph approximation requires extra reductions.
private lemma weak_chain_compact [IsFiniteMeasure ν] {ρ : X → ℝ} (hΩ : IsC2Domain Ω ρ)
    (hu : IsW1With 2 Ω u D) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    IsWeakGradientOn Ω (g ∘ u) (fun x => deriv g (u x) • D x) := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hg.continuous
  have hgc := hg.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := hc.deriv.exists_bound_of_continuous hgc
  have hi : Integrable (g ∘ u) ν := (MemLp.of_bound (p := 1)
    (hg.continuous.comp_aestronglyMeasurable hu.1.aestronglyMeasurable) B
    (Eventually.of_forall fun x => hB _)).integrable le_rfl
  have hj : Integrable (fun x => deriv g (u x) • D x) ν :=
    (hu.2.2.integrable (by norm_num)).bdd_smul C
      (hgc.comp_aestronglyMeasurable hu.1.aestronglyMeasurable) (Eventually.of_forall fun x => hC _)
  refine ⟨IntegrableOn.locallyIntegrableOn hi, IntegrableOn.locallyIntegrableOn hj, ?_⟩
  obtain ⟨p, he, hd⟩ := exists_energy hu.1 hu.2.2 hu.2.1
  let good := {q : energySpace Ω | ∃ ψ : X → ℝ, IsTestFunction ψ ∧
    (value Ω q : X → ℝ) =ᵐ[ν] ψ ∧ (slope Ω q : X → X) =ᵐ[ν] gradient ψ}
  have hp : p ∈ closure good := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨ψ, q, ht, hv, hd', hq⟩ := smooth_dense hΩ p δ hδ
    exact ⟨q, ⟨ψ, ht, hv, hd'⟩, by rwa [dist_comm, dist_eq_norm]⟩
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.mp hp
  choose f hf hv hD using show ∀ n, ∃ ψ : X → ℝ, IsTestFunction ψ ∧
    (value Ω (q n) : X → ℝ) =ᵐ[ν] ψ ∧ (slope Ω (q n) : X → X) =ᵐ[ν] gradient ψ from hq
  obtain ⟨m, hmono, hm⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((value Ω).continuous.tendsto p).comp hlim)).exists_seq_tendsto_ae
  have ht : ∀ᵐ x ∂ν, Tendsto (fun n => f (m n) x) atTop (𝓝 (u x)) := by
    filter_upwards [he, hm, ae_all_iff.mpr hv] with x hx hy hz
    rw [← hx]
    exact hy.congr (fun n => hz (m n))
  intro ψ hψ hs v
  have hdψ : Continuous (fun x => fderiv ℝ ψ x v) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hleft : Tendsto (fun n => ∫ x in Ω, g (f (m n) x) * fderiv ℝ ψ x v) atTop
      (𝓝 (∫ x in Ω, (g ∘ u) x * fderiv ℝ ψ x v)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => B * ‖fderiv ℝ ψ x v‖)
      (fun n => ((hg.continuous.comp (hf (m n)).1.continuous).mul hdψ).aestronglyMeasurable)
      ((hdψ.integrable_of_hasCompactSupport (hψ.2.fderiv_apply (𝕜 := ℝ) v)).norm.const_mul _)
    · exact fun n => Eventually.of_forall fun x => by
        rw [Pi.mul_apply, norm_mul]
        exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    · filter_upwards [ht] with x hx
      exact ((hg.continuous.tendsto _).comp hx).mul_const _
  have hright := chain_pairing hψ v hgc hc.deriv (fun n => hf (m n)) hu.1 ht
    ((((slope Ω).continuous.tendsto p).comp hlim).comp hmono.tendsto_atTop) (fun n => hD (m n)) hd
  apply tendsto_nhds_unique hleft
  refine hright.neg.congr (fun n => ?_)
  let φ := f (m n)
  have hφ := (hf (m n)).1
  have hgrad : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ X).symm.continuous.comp (hφ.continuous_fderiv (by simp))
  have hw : IsWeakGradientOn Ω (g ∘ φ) (fun x => deriv g (φ x) • gradient φ x) := by
    refine isWeakGradientOn_of_hasFDerivAt ?_ ((hgc.comp hφ.continuous).smul hgrad) Ω
    intro x
    have hsm : innerSL ℝ (deriv g (φ x) • gradient φ x) =
        deriv g (φ x) • innerSL ℝ (gradient φ x) := by
      ext y
      exact real_inner_smul_left (gradient φ x) y (deriv g (φ x))
    change HasFDerivAt (g ∘ φ) (innerSL ℝ (deriv g (φ x) • gradient φ x)) x
    rw [hsm]
    exact ((hg.differentiable (by simp)) (φ x)).hasDerivAt.comp_hasFDerivAt x
      (hφ.differentiable (by simp) x).hasGradientAt.hasFDerivAt
  exact (hw.2.2 ψ hψ hs v).symm

/-- Composing a bounded `H¹` function on a bounded domain with a regular `C²` defining
function with a scalar `C¹` map multiplies its weak gradient by the derivative of that map
at the given values. Essential boundedness suffices. -/
public theorem weak_chain [IsFiniteMeasure ν] {ρ : X → ℝ} (hΩ : IsC2Domain Ω ρ)
    (hu : IsW1With 2 Ω u D) {B : ℝ} (hb : ∀ᵐ x ∂ν, ‖u x‖ ≤ B)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    IsWeakGradientOn Ω (g ∘ u) (fun x => deriv g (u x) • D x) := by
  let b : ContDiffBump (0 : ℝ) := ⟨|B| + 1, |B| + 2, by positivity, by linarith⟩
  have he : ∀ᵐ x ∂ν, (fun z => b z * g z) =ᶠ[𝓝 (u x)] g := by
    filter_upwards [hb] with x hx
    have hx' : u x ∈ Metric.ball (0 : ℝ) b.rIn := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hx (by change B < |B| + 1; linarith [le_abs_self B])
    filter_upwards [b.eventuallyEq_one_of_mem_ball hx'] with z hz
    simp [hz]
  refine weak_congr (weak_chain_compact hΩ hu (b.contDiff.mul hg) b.hasCompactSupport.mul_right)
    (he.mono fun x hx => hx.eq_of_nhds) ?_
  filter_upwards [he] with x hx
  rw [hx.deriv_eq]

private lemma linear_gradient [IsFiniteMeasure ν] {v : X → ℝ} {G : X → X}
    (hu : IsW1With 2 Ω u D) (hv : IsW1With 2 Ω v G) (a b : ℝ) :
    IsW1With 2 Ω (fun x => a * u x + b * v x) (fun x => a • D x + b • G x) := by
  obtain ⟨p, hp, hp'⟩ := exists_energy hu.1 hu.2.2 hu.2.1
  obtain ⟨q, hq, hq'⟩ := exists_energy hv.1 hv.2.2 hv.2.1
  let r := a • p + b • q
  refine ⟨(hu.1.const_mul a).add (hv.1.const_mul b),
    weak_congr ((mem_energy_iff _).mp r.property) ?_ ?_,
    (hu.2.2.const_smul a).add (hv.2.2.const_smul b)⟩
  · change (value Ω r : X → ℝ) =ᵐ[ν] _
    unfold r
    rw [map_add, map_smul, map_smul]
    filter_upwards [Lp.coeFn_add (a • value Ω p) (b • value Ω q), Lp.coeFn_smul a (value Ω p),
      Lp.coeFn_smul b (value Ω q), hp, hq] with x hx h₁ h₂ h₃ h₄
    simp only [hx, Pi.add_apply, h₁, h₂, Pi.smul_apply, smul_eq_mul, h₃, h₄]
  · change (slope Ω r : X → X) =ᵐ[ν] _
    unfold r
    rw [map_add, map_smul, map_smul]
    filter_upwards [Lp.coeFn_add (a • slope Ω p) (b • slope Ω q), Lp.coeFn_smul a (slope Ω p),
      Lp.coeFn_smul b (slope Ω q), hp', hq'] with x hx h₁ h₂ h₃ h₄
    simp only [hx, Pi.add_apply, h₁, h₂, Pi.smul_apply, h₃, h₄]

private lemma test_product [IsFiniteMeasure ν] (hu : IsW1With 2 Ω u D)
    {w : X → ℝ} (hw : IsTestFunction w) :
    IsW1With 2 Ω (fun x => u x * w x) (fun x => u x • gradient w x + w x • D x) := by
  have hwm : MemLp w ∞ ν := hw.1.continuous.memLp_of_hasCompactSupport hw.2
  have hgc : Continuous (gradient w) :=
    (InnerProductSpace.toDual ℝ X).symm.continuous.comp (hw.1.continuous_fderiv (by simp))
  have hgs : HasCompactSupport (gradient w) :=
    (hw.2.fderiv (𝕜 := ℝ)).comp_left (g := (InnerProductSpace.toDual ℝ X).symm) (map_zero _)
  have hgm : MemLp (gradient w) ∞ ν := hgc.memLp_of_hasCompactSupport hgs
  have h₁ : MemLp (fun x => u x * w x) 2 ν := hu.1.mul hwm
  have h₂ : MemLp (fun x => u x • gradient w x + w x • D x) 2 ν :=
    (hu.1.smul (r := 2) hgm).add (hwm.smul (r := 2) hu.2.2)
  refine ⟨h₁, ⟨IntegrableOn.locallyIntegrableOn (h₁.integrable (by norm_num)),
    IntegrableOn.locallyIntegrableOn (h₂.integrable (by norm_num)), ?_⟩, h₂⟩
  intro ψ hp hs v
  let d (f : X → ℝ) (x : X) := fderiv ℝ f x v
  have hd (f : X → ℝ) (hf : IsTestFunction f) : MemLp (d f) 2 ν :=
    ((hf.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hf.2.fderiv_apply (𝕜 := ℝ) v)
  have hi : Integrable (fun x => u x * w x * d ψ x) ν := h₁.integrable_mul (hd ψ hp)
  have hj : Integrable (fun x => u x * d w x * ψ x) ν :=
    (hu.1.integrable_mul (hd w hw)).mul_bdd (c := _)
      hp.1.continuous.aestronglyMeasurable (Eventually.of_forall
        (hp.2.exists_bound_of_continuous hp.1.continuous).choose_spec)
  have hk : Integrable (fun x => ⟪D x, v⟫ * (w x * ψ x)) ν := by
    have hwψ := hw.1.continuous.mul hp.1.continuous
    obtain ⟨B, hB⟩ := hp.2.mul_left.exists_bound_of_continuous hwψ
    exact ((hu.2.2.integrable (by norm_num)).inner_const (𝕜 := ℝ) v).mul_bdd
      hwψ.aestronglyMeasurable (Eventually.of_forall hB)
  have he := hu.2.1.2.2 (fun x => w x * ψ x) ⟨hw.1.mul hp.1, hp.2.mul_left⟩
    (tsupport_mul_subset_right.trans hs) v
  have hprod (x : X) : u x * fderiv ℝ (fun x => w x * ψ x) x v =
      u x * w x * d ψ x + u x * d w x * ψ x := by
    rw [fderiv_fun_mul (hw.1.differentiable (by simp) x) (hp.1.differentiable (by simp) x)]
    change u x * (w x * d ψ x + ψ x * d w x) = _
    ring
  have hsum (x : X) : ⟪u x • gradient w x + w x • D x, v⟫ * ψ x =
      u x * d w x * ψ x + ⟪D x, v⟫ * (w x * ψ x) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_gradient_left]
    unfold d
    ring
  simp_rw [hprod, integral_add hi hj] at he
  simp_rw [hsum, integral_add hj hk]
  change (∫ x in Ω, u x * w x * d ψ x) = _
  linarith

variable {M : Model N}

private lemma kernel_energy [IsFiniteMeasure (volume.restrict M.Ω)] (ho : IsOpen M.Ω)
    (hb : Bornology.IsBounded M.Ω) (hJ : IsWeakGradientOn univ M.J D)
    (hu : MemLp u 2 (volume.restrict M.Ω)) :
    IsW1With 2 M.Ω (M.convolve u) (fun x => ∫ y in M.Ω, u y • D (x - y)) := by
  obtain ⟨_, _, h⟩ := kernel_bound ho hb (locallyIntegrableOn_univ.mp hJ.1)
  obtain ⟨_, _, h'⟩ := kernel_bound ho hb (locallyIntegrableOn_univ.mp hJ.2.1)
  refine ⟨?_, weak_convolution ho hb hJ (hu.integrable (by norm_num)), (h' _ hu).1⟩
  unfold Model.convolve
  simpa only [smul_eq_mul, mul_comm (u _)] using (h _ hu).1

/-- The scalar coefficient of the test function in the adjoint weight. -/
@[expose] public def coefficient (M : Model N) (φ : X → ℝ) (x : X) : ℝ :=
  M.A * iteratedDeriv 2 M.F (φ x) + M.B * M.kernelMass x

/-- Candidate weak gradient of the scalar coefficient, given the spatial gradients of
the state and the interaction kernel. -/
@[expose] public def coefficientGradient (M : Model N) (D : X → X) (φ : X → ℝ)
    (G : X → X) (x : X) : X :=
  M.A • (iteratedDeriv 3 M.F (φ x) • G x) + M.B • ∫ y in M.Ω, D (x - y)

/-- Candidate gradient of the adjoint weight with state and test gradients supplied. -/
@[expose] public def weightGradient (M : Model N) (D : X → X) (φ : X → ℝ) (G : X → X)
    (w : X → ℝ) (V : X → X) (x : X) : X :=
  coefficient M φ x • V x + w x • coefficientGradient M D φ G x -
    M.B • ∫ y in M.Ω, w y • D (x - y)

private lemma potential_energy [IsFiniteMeasure ν] {ρ : X → ℝ} (hΩ : IsC2Domain Ω ρ)
    (hu : IsW1With 2 Ω u D) {B : ℝ} (hb : ∀ᵐ x ∂ν, ‖u x‖ ≤ B) {F : ℝ → ℝ}
    (hF : ContDiff ℝ 4 F) :
    IsW1With 2 Ω (fun x => iteratedDeriv 2 F (u x)) (fun x => iteratedDeriv 3 F (u x) • D x) := by
  have h : ContDiff ℝ 1 (iteratedDeriv 2 F) := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
    have hd : ContDiff ℝ 3 (deriv F) := ContDiff.deriv' (n := 3) hF
    exact (ContDiff.deriv' (n := 2) hd).of_le (by decide)
  have h' : deriv (iteratedDeriv 2 F) = iteratedDeriv 3 F := (iteratedDeriv_succ ..).symm
  have hx : ∀ᵐ x ∂ν, u x ∈ Metric.closedBall (0 : ℝ) B := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hb
  have hmem (g : ℝ → ℝ) (hg : Continuous g) (p : ℝ≥0∞) : MemLp (g ∘ u) p ν := by
    obtain ⟨C, hc⟩ := (isCompact_closedBall (0 : ℝ) B).exists_bound_of_continuousOn hg.continuousOn
    exact MemLp.of_bound (hg.comp_aestronglyMeasurable hu.1.aestronglyMeasurable) C
      (hx.mono fun x hx' => hc _ hx')
  rw [← h']
  exact ⟨hmem _ h.continuous 2, weak_chain hΩ hu hb h,
    (hmem _ (h.continuous_deriv le_rfl) ∞).smul hu.2.2⟩

/-- On a bounded domain given by a regular `C²` defining function, a full-space weak
gradient of the kernel, `B2`, and an essentially bounded `H¹` state suffice for the adjoint
weight of any smooth compactly supported test to lie in `H¹` with the displayed gradient. -/
public theorem test_weight [IsFiniteMeasure (volume.restrict M.Ω)] {ρ : X → ℝ}
    (hΩ : IsC2Domain M.Ω ρ) (hJ : IsWeakGradientOn univ M.J D) (hF : M.B2)
    {φ : X → ℝ} {G : X → X} (hφ : IsW1With 2 M.Ω φ G) {B : ℝ}
    (hb : ∀ᵐ x ∂(volume.restrict M.Ω), ‖φ x‖ ≤ B) {w : X → ℝ} (hw : IsTestFunction w) :
    IsW1With 2 M.Ω (M.adjointWeight φ w) (weightGradient M D φ G w (gradient w)) := by
  have ho : IsOpen M.Ω := by
    rw [hΩ.2.2.2.1]
    exact isOpen_lt hΩ.2.2.1.continuous continuous_const
  have ha : IsW1With 2 M.Ω M.kernelMass (fun x => ∫ y in M.Ω, D (x - y)) := by
    have h := kernel_energy ho hΩ.2.1 hJ (memLp_const (1 : ℝ))
    unfold Model.convolve at h
    unfold Model.kernelMass
    simpa only [mul_one, one_smul] using h
  have hd := linear_gradient (potential_energy hΩ hφ hb hF) ha M.A M.B
  have hw' := kernel_energy ho hΩ.2.1 hJ
    (hw.1.continuous.memLp_of_hasCompactSupport (p := 2) hw.2)
  unfold Model.adjointWeight weightGradient coefficient coefficientGradient
  simpa only [one_mul, one_smul, neg_mul, neg_smul, sub_eq_add_neg] using
    linear_gradient (test_product hd hw) hw' 1 (-M.B)

end

end Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint
