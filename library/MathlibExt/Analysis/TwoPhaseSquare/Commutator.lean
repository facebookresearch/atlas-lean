/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TwoPhaseSquare.Compact
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A bound for transport of a smoothed coefficient

When the product `d b` is divergence free, subtract its pairing with the translated kernel
from the derivative of the smoothing along `b`. Only translation differences of `b` remain.
Their local square-mean bound cancels the extra power of the radius in the derivative.
-/

open MeasureTheory Filter Topology Set Function Metric Real
open scoped ContDiff Convolution

noncomputable section
namespace MathlibExt.Analysis.TwoPhaseSquare

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "L" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)

variable {b : E → E} {d : E → ℝ} {K : Set E} {M C : ℝ}

private def bump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : E) :=
  ⟨r / 2, r, half_pos hr, half_lt_self hr⟩

private lemma kernel_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ (r : ℝ) (hr : 0 < r) (x : E),
    ‖fderiv ℝ ((bump r hr).normed volume) x‖ ≤ D / r ^ 3 := by
  let ψ := bump 1 one_pos
  let ρ := ψ.normed volume
  have hd : ContDiff ℝ ∞ ρ := ψ.contDiff_normed
  obtain ⟨D, hD⟩ := (ψ.hasCompactSupport_normed.fderiv ℝ).exists_bound_of_continuous
    (hd.continuous_fderiv (by simp))
  refine ⟨D, (norm_nonneg _).trans (hD 0), fun r hr x => ?_⟩
  have eq (y : E) : bump r hr y = ψ (r⁻¹ • y) := by
    rw [ContDiffBump.apply, ContDiffBump.apply]
    simp only [bump, ψ, sub_zero, smul_smul]
    rw [show r / (r / 2) = 1 / (1 / 2 : ℝ) by field_simp,
      show (r / 2)⁻¹ = (1 / 2 : ℝ)⁻¹ * r⁻¹ by field_simp]
  have he : (bump r hr).normed volume = fun y => (r ^ 2)⁻¹ * ρ (r⁻¹ • y) := by
    ext y
    unfold ρ
    simp_rw [ContDiffBump.normed_def, eq]
    rw [Measure.integral_comp_smul_of_nonneg volume (⇑ψ) r⁻¹ (hR := (inv_pos.mpr hr).le),
      finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul]
    ring
  have hlin : HasFDerivAt (fun y : E => r⁻¹ • y) (r⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_smul r⁻¹
  have hcomp := (((hd.differentiable (by simp)) (r⁻¹ • x)).hasFDerivAt.comp x hlin).const_mul
    (r ^ 2)⁻¹
  rw [he]
  change ‖fderiv ℝ (fun y => (r ^ 2)⁻¹ * (ρ ∘ (fun z : E => r⁻¹ • z)) y) x‖ ≤ _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
    norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (r ^ 2)⁻¹),
    Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hD _) (inv_pos.mpr hr).le) (by positivity)) ?_
  field_simp
  exact le_rfl

private lemma transport_formula (hd : LocallyIntegrable d) (hb : MemLp b 2)
    (hm : ∀ x, ‖d x‖ ≤ M)
    (hdiv : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, d x * fderiv ℝ φ x (b x)) = 0)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (x : E) :
    fderiv ℝ (d ⋆[L, volume] ρ) x (b x) = ∫ y, d y * fderiv ℝ ρ (x - y) (b x - b y) := by
  let τ := Homeomorph.subLeft x
  let D (y : E) := fderiv ℝ ρ (x - y)
  have hD : Continuous D := (hρ.continuous_fderiv (by simp)).comp τ.continuous
  have hDc : HasCompactSupport D := (hc.fderiv ℝ).comp_homeomorph τ
  have hi : Integrable (fun y => d y * D y (b y)) := by
    have hD2 : MemLp D 2 := hD.memLp_of_hasCompactSupport hDc
    have hDi : Integrable (fun y => D y (b y)) := by
      have hcon : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
        continuous_fst.clm_apply continuous_snd
      exact (hD2.norm.integrable_mul hb.norm).mono'
        (hcon.comp_aestronglyMeasurable (hD2.aestronglyMeasurable.prodMk hb.aestronglyMeasurable))
        (Eventually.of_forall fun y => (D y).le_opNorm _)
    exact hDi.bdd_mul hd.aestronglyMeasurable (Eventually.of_forall hm)
  have hc' : ContDiff ℝ ∞ (ρ ∘ τ) := hρ.comp (contDiff_const.sub contDiff_id)
  have hcancel : (∫ y, d y * D y (b y)) = 0 := by
    have ht (y : E) : HasFDerivAt (⇑τ) (-ContinuousLinearMap.id ℝ E) y := by
      exact (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
    have e (y) : fderiv ℝ (ρ ∘ τ) y (b y) = -D y (b y) := by
      rw [(((hρ.differentiable (by simp)) (τ y)).hasFDerivAt.comp y (ht y)).fderiv,
        ContinuousLinearMap.comp_apply, neg_apply, map_neg]
      rfl
    have h := hdiv (ρ ∘ τ) hc' (hc.comp_homeomorph τ)
    simp_rw [e, mul_neg, integral_neg, neg_eq_zero] at h
    exact h
  have hconst : Integrable (fun y => d y * D y (b x)) := by
    have hdc : HasCompactSupport (fun y => D y (b x)) :=
      hDc.comp_left (g := fun f : E →L[ℝ] ℝ => f (b x)) (by simp)
    exact ((hD.clm_apply continuous_const).integrable_of_hasCompactSupport hdc).bdd_mul
      hd.aestronglyMeasurable (Eventually.of_forall hm)
  have he : fderiv ℝ (d ⋆[L, volume] ρ) x (b x) = ∫ y, d y * D y (b x) := by
    have he' := (hc.hasFDerivAt_convolution_right L hd (hρ.of_le (by simp)) x).fderiv
    have him := (hc.fderiv ℝ).convolutionExists_right (ContinuousLinearMap.precompR E L) hd
      (hρ.continuous_fderiv (by simp)) x
    rw [he', convolution_def, ContinuousLinearMap.integral_apply him]
    rfl
  rw [he, ← sub_zero (∫ y, d y * D y (b x)), ← hcancel, ← integral_sub hconst hi]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only [D, map_sub, mul_sub])

private lemma point_bound (hd : LocallyIntegrable d) (hb : MemLp b 2)
    (hm : ∀ x, ‖d x‖ ≤ M)
    (hdiv : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, d x * fderiv ℝ φ x (b x)) = 0)
    {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    (hder : ∀ x, ‖fderiv ℝ ((bump r hr).normed volume) x‖ ≤ D / r ^ 3) (x : E) :
    (fderiv ℝ (d ⋆[L, volume] (bump r hr).normed volume) x (b x)) ^ 2 ≤
      (M * (D / r ^ 3)) ^ 2 * (r ^ 2 * π) *
        ∫ y in closedBall (0 : E) r, ‖b (x + y) - b x‖ ^ 2 := by
  let B := closedBall (0 : E) r
  let ρ := (bump r hr).normed volume
  let f (y : E) := d (x + y) * fderiv ℝ ρ (-y) (b x - b (x + y))
  let A := M * (D / r ^ 3)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm 0)
  have hA : 0 ≤ A := by unfold A; positivity
  have hc : HasCompactSupport ρ := (bump r hr).hasCompactSupport_normed
  have hρ : ContDiff ℝ ∞ ρ := (bump r hr).contDiff_normed
  have hfin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hvol : volume.real B = r ^ 2 * π := by
    rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal pi_pos.le]
  have hz (y) (hy : y ∉ B) : f y = 0 := by
    have hn : -y ∉ tsupport ρ := by
      unfold ρ
      rw [ContDiffBump.tsupport_normed_eq]
      simpa [B, mem_closedBall, bump] using hy
    unfold f
    rw [fderiv_of_notMem_tsupport ℝ hn, zero_apply, mul_zero]
  have hpoint (y : E) : ‖f y‖ ≤ A * ‖b (x + y) - b x‖ := by
    unfold f A
    rw [norm_mul, mul_assoc, norm_sub_rev (b (x + y))]
    refine mul_le_mul (hm _) ?_ (norm_nonneg _) hM
    exact ((fderiv ℝ ρ (-y)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hder _) (norm_nonneg _))
  have hs := measurePreserving_add_left volume x
  have hb' := hb.comp_measurePreserving hs
  have hi : MemLp (fun y => b (x + y) - b x) 2 (volume.restrict B) := by
    have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hfin.lt_top⟩
    exact (hb'.restrict B).sub (memLp_const _)
  have hfm : AEStronglyMeasurable f volume := by
    have hcon : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (hd.aestronglyMeasurable.comp_quasiMeasurePreserving hs.quasiMeasurePreserving).mul
      (hcon.comp_aestronglyMeasurable
        (((hρ.continuous_fderiv (by simp)).comp continuous_neg).aestronglyMeasurable.prodMk
          (aestronglyMeasurable_const.sub hb'.aestronglyMeasurable)))
  have hfi : MemLp f 2 (volume.restrict B) :=
    (hi.norm.const_mul A).mono' hfm.restrict (Eventually.of_forall hpoint)
  rw [transport_formula hd hb hm hdiv hρ hc x, ← integral_add_left_eq_self _ x]
  simp_rw [show ∀ y : E, x - (x + y) = -y by intro y; abel]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (integral_sq_bound hfin hfi).trans ?_
  rw [hvol, mul_comm (A ^ 2) (r ^ 2 * π), mul_assoc (r ^ 2 * π) (A ^ 2),
    ← integral_const_mul (A ^ 2)]
  refine mul_le_mul_of_nonneg_left
    (integral_mono hfi.integrable_sq (hi.norm.integrable_sq.const_mul (A ^ 2)) ?_) (by positivity)
  intro y
  simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using
    (pow_le_pow_left₀ (norm_nonneg _) (hpoint y) 2)

private lemma integrate_bound (hb : MemLp b 2) (hb' : Measurable b)
    {r : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hs : ∀ y ∈ closedBall (0 : E) r, (∫ x in K, ‖b (x + y) - b x‖ ^ 2) ≤ C * ‖y‖ ^ 2)
    {D : ℝ} {v : E → ℝ} (hv : Measurable v)
    (he : ∀ x, (v x) ^ 2 ≤ (M * (D / r ^ 3)) ^ 2 * (r ^ 2 * π) *
      ∫ y in closedBall (0 : E) r, ‖b (x + y) - b x‖ ^ 2) :
    (∫ x in K, v x ^ 2) ≤ (M * D * π) ^ 2 * C := by
  let B := closedBall (0 : E) r
  let A := (M * (D / r ^ 3)) ^ 2 * (r ^ 2 * π)
  let F (x y : E) := ‖b (x + y) - b x‖ ^ 2
  have hA : 0 ≤ A := by unfold A; positivity
  have hfin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hm : Measurable (uncurry F) := by unfold F uncurry; fun_prop
  have bound : ∀ᵐ y ∂volume.restrict B, (∫ x in K, F x y) ≤ C * r ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    exact (hs y hy).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (by simpa [B, mem_closedBall] using hy : ‖y‖ ≤ r) 2) hC)
  have hi : Integrable (uncurry F) ((volume.restrict K).prod (volume.restrict B)) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun y => ((hb.comp_measurePreserving
        (measurePreserving_add_right volume y)).sub hb).norm.integrable_sq.integrableOn
    · have hm' := (hm.stronglyMeasurable.norm.integral_prod_left' (μ := volume.restrict K))
      refine (integrableOn_const (C := C * r ^ 2) hfin).mono' hm'.aestronglyMeasurable ?_
      filter_upwards [bound] with y hy
      simp only [uncurry, show ∀ x y, ‖F x y‖ = F x y from fun x y =>
        Real.norm_of_nonneg (sq_nonneg _)]
      rwa [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  have hi' := hi.integral_prod_left.const_mul A
  have hvi : IntegrableOn (fun x => v x ^ 2) K := by
    refine hi'.mono' (hv.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he x
  refine (integral_mono hvi hi' he).trans ?_
  change (∫ x in K, A * ∫ y in B, F x y) ≤ _
  rw [integral_const_mul, integral_integral_swap hi]
  refine (mul_le_mul_of_nonneg_left (integral_mono_ae hi.integral_prod_right
    (integrableOn_const hfin) bound) hA).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, measureReal_def, EuclideanSpace.volume_closedBall_fin_two,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal pi_pos.le]
  unfold A
  field_simp

/-- Let `d` be a bounded locally integrable scalar function and `b` a measurable square-integrable
planar field with `div (d b) = 0` distributionally. If the squared translation error of `b` on a
set `K` is bounded by a constant times squared step length for small translations, there are
smooth functions tending to `d` almost everywhere whose derivatives along `b` have eventually
bounded squared integrals on that set. -/
public lemma smooth_transport (hd : LocallyIntegrable d) (hb : MemLp b 2)
    (hb' : Measurable b) (hm : ∀ x, ‖d x‖ ≤ M)
    (hdiv : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, d x * fderiv ℝ φ x (b x)) = 0)
    (hstep : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝 (0 : E),
      (∫ x in K, ‖b (x + h) - b x‖ ^ 2) ≤ C * ‖h‖ ^ 2) :
    ∃ (f : ℕ → E → ℝ) (B : ℝ), (∀ n, ContDiff ℝ ∞ (f n)) ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => f n x) atTop (𝓝 (d x))) ∧
      ∀ᶠ n in atTop, (∫ x in K, (fderiv ℝ (f n) x (b x)) ^ 2) ≤ B := by
  obtain ⟨C, hC, hstep⟩ := hstep
  obtain ⟨δ, hd₀, hδ⟩ := nhds_basis_closedBall.mem_iff.mp hstep
  obtain ⟨D, hD, hder⟩ := kernel_bound
  let r (n : ℕ) := 1 / (n + 1 : ℝ)
  have hr (n) : 0 < r n := by unfold r; positivity
  have hr' : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let ψ (n : ℕ) := bump (r n) (hr n)
  let f (n : ℕ) := d ⋆[L, volume] (ψ n).normed volume
  have hf n : ContDiff ℝ ∞ (f n) := (ψ n).hasCompactSupport_normed.contDiff_convolution_right L
    hd (ψ n).contDiff_normed
  refine ⟨f, (M * D * π) ^ 2 * C, hf, ?_, ?_⟩
  · have ht := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := ψ)
      (K := 2) hr' (Eventually.of_forall fun n => by
        change r n ≤ 2 * (r n / 2); linarith) hd
    have e (n) : f n = (ψ n).normed volume ⋆[L, volume] d := by
      ext x
      unfold f
      rw [convolution_eq_swap, convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]
    simp_rw [e]
    exact ht
  · filter_upwards [hr'.eventually (gt_mem_nhds hd₀)] with n hn
    have hm' : Measurable (fun x => fderiv ℝ (f n) x (b x)) := by
      have hc : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
        continuous_fst.clm_apply continuous_snd
      exact hc.measurable.comp (((hf n).continuous_fderiv (by simp)).measurable.prodMk hb')
    exact integrate_bound hb hb' (hr n) hC (fun y hy => hδ
      (closedBall_subset_closedBall hn.le hy)) hm'
      (point_bound hd hb hm hdiv (hr n) hD (hder _ _))

end MathlibExt.Analysis.TwoPhaseSquare
