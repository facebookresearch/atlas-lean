/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Outgoing Helmholtz Green's function and the Sommerfeld radiation condition -/

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open Laplacian

namespace WantedExt.Physics

section Helpers

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def eb (i : Fin 3) : E3 := EuclideanSpace.basisFun (Fin 3) ℝ i

private lemma inner_eb (x : E3) (i : Fin 3) : ⟪eb i, x⟫ = x i := by
  simp [eb, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

private lemma sum_sq_coord (x : E3) : ∑ i : Fin 3, (x i) ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]

private lemma sum_coord_mul (x v : E3) : ∑ i : Fin 3, x i * v i = ⟪x, v⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

private lemma integrable_fin3_sum {f : Fin 3 → E3 → ℂ}
    (hf : ∀ i : Fin 3, Integrable (f i) volume) :
    Integrable (fun x => ∑ i : Fin 3, f i x) volume := by
  simp_rw [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

private lemma integral_fin3_sum {f : Fin 3 → E3 → ℂ}
    (hf : ∀ i : Fin 3, Integrable (f i) volume) :
    ∫ x, (∑ i : Fin 3, f i x) ∂volume = ∑ i : Fin 3, ∫ x, f i x ∂volume := by
  have hfun : (fun x => ∑ i : Fin 3, f i x) = fun x => (f 0 x + f 1 x) + f 2 x := by
    funext x; exact Fin.sum_univ_three (fun i => f i x)
  rw [hfun, integral_add (f := fun x => f 0 x + f 1 x) ((hf 0).add (hf 1)) (hf 2),
    integral_add (hf 0) (hf 1), Fin.sum_univ_three]

/-! ### Section 1: Cartesian Laplacian and integration by parts on `ℝ³` -/

private lemma hasFDerivAt_norm_ne {x : E3} (hx : x ≠ 0) :
    HasFDerivAt (fun z : E3 => ‖z‖) ((‖x‖⁻¹ : ℝ) • innerSL ℝ x) x := by
  have hsq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hpos : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hcomp := (Real.hasDerivAt_sqrt hpos).comp_hasFDerivAt x hsq
  have hcomp' := hcomp.congr_of_eventuallyEq
    (Eventually.of_forall fun z => (Real.sqrt_sq (norm_nonneg z)).symm)
  convert hcomp' using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, Real.sqrt_sq (norm_nonneg x)]
  field_simp [norm_ne_zero_iff.mpr hx]

private lemma hasFDerivAt_norm_sub_ne {x y : E3} (hxy : x ≠ y) :
    HasFDerivAt (fun z : E3 => ‖z - y‖) ((‖x - y‖⁻¹ : ℝ) • innerSL ℝ (x - y)) x := by
  have hsub : HasFDerivAt (fun z : E3 => z - y) (ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).sub_const y
  have h := (hasFDerivAt_norm_ne (sub_ne_zero.mpr hxy)).comp x hsub
  rwa [ContinuousLinearMap.comp_id] at h

private lemma fderiv_norm_sub_apply {x y : E3} (hxy : x ≠ y) (v : E3) :
    fderiv ℝ (fun z : E3 => ‖z - y‖) x v = ⟪x - y, v⟫ / ‖x - y‖ := by
  rw [(hasFDerivAt_norm_sub_ne hxy).fderiv]
  simp [div_eq_inv_mul, smul_eq_mul, inner_sub_left]

private lemma laplacian_eq_sum_second_fderiv {f : E3 → ℂ} {x : E3}
    (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = ∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ f z (eb i)) x (eb i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
    exact h1.differentiableAt (by norm_num)
  have hclm := (hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (eb i) x)).fderiv
  have happ := congrArg (fun L => L (eb i)) hclm
  simpa [eb] using happ.symm

private lemma continuous_laplacian {f : E3 → ℂ} (hf : ContDiff ℝ 2 f) :
    Continuous (Δ f) := by
  have hfun : Δ f = fun x =>
      (fderiv ℝ (fun z => fderiv ℝ f z (eb 0)) x (eb 0) +
       fderiv ℝ (fun z => fderiv ℝ f z (eb 1)) x (eb 1)) +
       fderiv ℝ (fun z => fderiv ℝ f z (eb 2)) x (eb 2) := by
    funext x
    rw [laplacian_eq_sum_second_fderiv hf.contDiffAt, Fin.sum_univ_three]
  rw [hfun]
  have hterm : ∀ i : Fin 3,
      Continuous (fun x => fderiv ℝ (fun z => fderiv ℝ f z (eb i)) x (eb i)) :=
    fun i =>
      (((hf.fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiff_const).continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

private lemma continuousAt_laplacian {f : E3 → ℂ} {x : E3} (hf : ContDiffAt ℝ 2 f x) :
    ContinuousAt (Δ f) x := by
  have hev : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 f z := hf.eventually (by norm_num)
  have heq : Δ f =ᶠ[𝓝 x] fun z =>
      (fderiv ℝ (fun w => fderiv ℝ f w (eb 0)) z (eb 0) +
       fderiv ℝ (fun w => fderiv ℝ f w (eb 1)) z (eb 1)) +
       fderiv ℝ (fun w => fderiv ℝ f w (eb 2)) z (eb 2) :=
    hev.mono fun z hz => by rw [laplacian_eq_sum_second_fderiv hz, Fin.sum_univ_three]
  have hterm : ∀ i : Fin 3,
      ContinuousAt (fun z => fderiv ℝ (fun w => fderiv ℝ f w (eb i)) z (eb i)) x := fun i =>
    (((hf.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  exact (((hterm 0).add (hterm 1)).add (hterm 2)).congr heq.symm

private lemma laplacian_eq_zero_of_eventuallyEq_const {f : E3 → ℂ} {x : E3} {c : ℂ}
    (h : f =ᶠ[𝓝 x] fun _ => c) : Δ f x = 0 := by
  rw [(InnerProductSpace.laplacian_congr_nhds h).self_of_nhds, InnerProductSpace.laplacian_const]
  rfl

private lemma laplacian_mul_at {a b : E3 → ℂ} {x : E3}
    (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) :
    Δ (fun z => a z * b z) x =
      Δ a x * b x + 2 * ∑ i : Fin 3, fderiv ℝ a x (eb i) * fderiv ℝ b x (eb i) + a x * Δ b x := by
  have hab : ContDiffAt ℝ 2 (fun z => a z * b z) x := ha.mul hb
  rw [laplacian_eq_sum_second_fderiv hab, laplacian_eq_sum_second_fderiv ha,
    laplacian_eq_sum_second_fderiv hb]
  have hmul_sum : ∀ i : Fin 3,
      fderiv ℝ (fun z => fderiv ℝ (fun w => a w * b w) z (eb i)) x (eb i) =
        fderiv ℝ (fun z => fderiv ℝ a z (eb i)) x (eb i) * b x +
        2 * (fderiv ℝ a x (eb i) * fderiv ℝ b x (eb i)) +
        a x * fderiv ℝ (fun z => fderiv ℝ b z (eb i)) x (eb i) := by
    intro i
    have hda : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ a z :=
      (ha.eventually (by norm_num)).mono fun z hz => hz.differentiableAt (by norm_num)
    have hdb : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ b z :=
      (hb.eventually (by norm_num)).mono fun z hz => hz.differentiableAt (by norm_num)
    have heq : (fun z => fderiv ℝ (fun w => a w * b w) z (eb i)) =ᶠ[𝓝 x]
        fun z => fderiv ℝ a z (eb i) * b z + a z * fderiv ℝ b z (eb i) := by
      filter_upwards [hda, hdb] with z hza hzb
      have h := (hza.hasFDerivAt.mul hzb.hasFDerivAt).fderiv
      have happ := congrArg (fun L => L (eb i)) h
      simpa [Pi.mul_def, add_comm, mul_comm] using happ
    rw [heq.fderiv_eq]
    have hda1 : DifferentiableAt ℝ (fun z => fderiv ℝ a z (eb i)) x :=
      ((ha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
        (differentiableAt_const _)
    have hdb1 : DifferentiableAt ℝ (fun z => fderiv ℝ b z (eb i)) x :=
      ((hb.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
        (differentiableAt_const _)
    have hda0 : DifferentiableAt ℝ a x := ha.differentiableAt (by norm_num)
    have hdb0 : DifferentiableAt ℝ b x := hb.differentiableAt (by norm_num)
    have h1 := (hda1.hasFDerivAt.mul hdb0.hasFDerivAt).add
      (hda0.hasFDerivAt.mul hdb1.hasFDerivAt)
    have happ := congrArg (fun L => L (eb i)) h1.fderiv
    simp only [Pi.add_def, Pi.mul_def, add_apply,
      smul_apply, smul_eq_mul] at happ
    rw [happ]
    ring
  simp_rw [hmul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma integral_fderiv_basis_eq_zero {F : E3 → ℂ}
    (hF : ContDiff ℝ 1 F) (hsupp : HasCompactSupport F) (i : Fin 3) :
    ∫ x : E3, fderiv ℝ F x (eb i) ∂volume = 0 := by
  let toE : (Fin 3 → ℝ) ≃ᵐ E3 := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hmp1 : MeasurePreserving toE volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  let split : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have hmp2 : MeasurePreserving split volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  let Φ : ℝ × (Fin 2 → ℝ) ≃ᵐ E3 := split.symm.trans toE
  have hmp : MeasurePreserving Φ volume volume := hmp1.comp hmp2.symm
  have hint_E3 : Integrable (fun x : E3 => fderiv ℝ F x (eb i)) volume := by
    have hcont : Continuous (fun x : E3 => fderiv ℝ F x (eb i)) :=
      (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hcs : HasCompactSupport (fun x : E3 => fderiv ℝ F x (eb i)) := by
      refine hsupp.mono' ?_
      intro x hx
      by_contra hnot
      have h0 : F =ᶠ[𝓝 x] 0 := by
        have hopen : IsOpen (tsupport F)ᶜ := isClosed_tsupport F |>.isOpen_compl
        filter_upwards [hopen.mem_nhds hnot] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      have hdf : fderiv ℝ F x = 0 := by rw [h0.fderiv_eq]; simp
      exact hx (by simp [hdf])
    exact hcont.integrable_of_hasCompactSupport hcs
  rw [← hmp.integral_comp' (g := fun x : E3 => fderiv ℝ F x (eb i))]
  have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => fderiv ℝ F (Φ p) (eb i))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb Φ.measurableEmbedding).mpr hint_E3
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint_prod]
  refine MeasureTheory.integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  have hΦ_eq : ∀ s : ℝ, Φ (s, y) = Φ (0, y) + s • eb i := by
    intro s
    ext j
    simp only [Φ, toE, split, eb, MeasurableEquiv.trans_apply,
      MeasurableEquiv.piFinSuccAbove_symm_apply, MeasurableEquiv.coe_toLp,
      EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.ofLp_single, Pi.single_apply]
    by_cases hji : j = i
    · subst hji; simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      simp [Fin.succAbove_ne]
  have hΦ_fun : (fun s : ℝ => Φ (s, y)) = fun s : ℝ => Φ (0, y) + s • eb i := funext hΦ_eq
  have hline : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => F (Φ (s, y))) (fderiv ℝ F (Φ (t, y)) (eb i)) t := by
    intro t
    have haff : HasDerivAt (fun s : ℝ => Φ (s, y)) (eb i) t := by
      rw [hΦ_fun]
      simpa using ((hasDerivAt_id t).smul_const (eb i)).const_add (Φ (0, y))
    exact (hF.differentiable (by norm_num) (Φ (t, y))).hasFDerivAt.comp_hasDerivAt t haff
  have hint_line : Integrable (fun s : ℝ => fderiv ℝ F (Φ (s, y)) (eb i)) volume := by
    have hcont : Continuous (fun s : ℝ => fderiv ℝ F (Φ (s, y)) (eb i)) := by
      have hΦc : Continuous (fun s : ℝ => Φ (s, y)) := by
        rw [hΦ_fun]; fun_prop
      exact ((hF.continuous_fderiv (by norm_num)).comp hΦc).clm_apply continuous_const
    have hcs : HasCompactSupport (fun s : ℝ => fderiv ℝ F (Φ (s, y)) (eb i)) := by
      obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : E3)
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -(R + ‖Φ (0, y)‖ + 1)) (b := R + ‖Φ (0, y)‖ + 1)) fun s hs => ?_
      have hmem : Φ (s, y) ∈ tsupport F := by
        by_contra hnot
        have h0 : F =ᶠ[𝓝 (Φ (s, y))] 0 := by
          filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hnot] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        have hdf : fderiv ℝ F (Φ (s, y)) = 0 := by rw [h0.fderiv_eq]; simp
        exact hs (by simp [hdf])
      have hnorm : ‖Φ (s, y)‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      have heb_norm : ‖eb i‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i
      have hs_le : |s| ≤ R + ‖Φ (0, y)‖ := by
        have h1 : |s| = ‖s • eb i‖ := by rw [norm_smul, Real.norm_eq_abs, heb_norm, mul_one]
        have h2 : s • eb i = Φ (s, y) - Φ (0, y) := by rw [hΦ_eq]; abel
        rw [h1, h2]
        exact (norm_sub_le _ _).trans (by linarith)
      rw [mem_Icc]
      constructor <;> linarith [abs_le.mp hs_le]
    exact hcont.integrable_of_hasCompactSupport hcs
  have hzero_tail : ∀ᶠ s : ℝ in atTop, F (Φ (s, y)) = 0 := by
    obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : E3)
    filter_upwards [eventually_gt_atTop (R + ‖Φ (0, y)‖ + 1)] with s hs
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hnorm : ‖Φ (s, y)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have heb_norm : ‖eb i‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i
    have h1 : |s| ≤ R + ‖Φ (0, y)‖ := by
      have h2 : |s| = ‖Φ (s, y) - Φ (0, y)‖ := by
        rw [hΦ_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, heb_norm, mul_one]
      rw [h2]; exact (norm_sub_le _ _).trans (by linarith)
    linarith [le_abs_self s]
  have hzero_bot : ∀ᶠ s : ℝ in atBot, F (Φ (s, y)) = 0 := by
    obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : E3)
    filter_upwards [eventually_lt_atBot (-(R + ‖Φ (0, y)‖ + 1))] with s hs
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hnorm : ‖Φ (s, y)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have heb_norm : ‖eb i‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i
    have h1 : |s| ≤ R + ‖Φ (0, y)‖ := by
      have h2 : |s| = ‖Φ (s, y) - Φ (0, y)‖ := by
        rw [hΦ_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, heb_norm, mul_one]
      rw [h2]; exact (norm_sub_le _ _).trans (by linarith)
    linarith [neg_le_abs s]
  have hlim_top : Tendsto (fun s : ℝ => F (Φ (s, y))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero_tail.mono fun _ h => h.symm)
  have hlim_bot : Tendsto (fun s : ℝ => F (Φ (s, y))) atBot (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero_bot.mono fun _ h => h.symm)
  simpa using MeasureTheory.integral_of_hasDerivAt_of_tendsto hline hint_line hlim_bot hlim_top

private lemma integral_mul_fderiv_eq_neg {f g : E3 → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) (i : Fin 3) :
    ∫ x : E3, f x * fderiv ℝ g x (eb i) ∂volume =
      -∫ x : E3, fderiv ℝ f x (eb i) * g x ∂volume := by
  have hprod_diff : ContDiff ℝ 1 (fun x => f x * g x) := hf.mul hg
  have hprod_supp : HasCompactSupport (fun x => f x * g x) := hsupp.mul_left
  have h0 := integral_fderiv_basis_eq_zero hprod_diff hprod_supp i
  have hderiv_eq : ∀ x : E3, fderiv ℝ (fun z => f z * g z) x (eb i) =
      fderiv ℝ f x (eb i) * g x + f x * fderiv ℝ g x (eb i) := by
    intro x
    have h := ((hf.differentiable (by norm_num) x).hasFDerivAt.mul
      (hg.differentiable (by norm_num) x).hasFDerivAt).fderiv
    have happ := congrArg (fun L => L (eb i)) h
    simpa [Pi.mul_def, add_comm, mul_comm] using happ
  simp_rw [hderiv_eq] at h0
  have hint1 : Integrable (fun x => fderiv ℝ f x (eb i) * g x) volume :=
    (((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
      hg.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  have hint2 : Integrable (fun x => f x * fderiv ℝ g x (eb i)) volume := by
    have hcs : HasCompactSupport (fun x => fderiv ℝ g x (eb i)) := by
      refine hsupp.mono' fun x hx => ?_
      by_contra hnot
      have hz : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      have hdf : fderiv ℝ g x = 0 := by rw [hz.fderiv_eq]; simp
      exact hx (by simp [hdf])
    exact (hf.continuous.mul
      ((hg.continuous_fderiv (by norm_num)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
      hcs.mul_left
  rw [integral_add hint1 hint2] at h0
  exact eq_neg_of_add_eq_zero_right h0

private lemma integral_mul_laplacian_symm {f g : E3 → ℂ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g) :
    ∫ x : E3, f x * Δ g x ∂volume = ∫ x : E3, Δ f x * g x ∂volume := by
  have hcs_dg : ∀ i : Fin 3, HasCompactSupport (fun x => fderiv ℝ g x (eb i)) := fun i => by
    refine hsupp.mono' fun x hx => ?_
    by_contra hnot
    have hz : g =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hdf : fderiv ℝ g x = 0 := by rw [hz.fderiv_eq]; simp
    exact hx (by simp [hdf])
  have hcs_ddg : ∀ i : Fin 3,
      HasCompactSupport (fun x => fderiv ℝ (fun z => fderiv ℝ g z (eb i)) x (eb i)) := fun i => by
    refine (hcs_dg i).mono' fun x hx => ?_
    by_contra hnot
    have hz : (fun z => fderiv ℝ g z (eb i)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport (fun z => fderiv ℝ g z (eb i))).isOpen_compl.mem_nhds hnot]
        with z hz
      exact image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ g z (eb i)) hz
    have hdf : fderiv ℝ (fun z => fderiv ℝ g z (eb i)) x = 0 := by rw [hz.fderiv_eq]; simp
    exact hx (by simp [hdf])
  have hcont_df : ∀ i : Fin 3, ContDiff ℝ 1 (fun z => fderiv ℝ f z (eb i)) := fun i =>
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hcont_dg : ∀ i : Fin 3, ContDiff ℝ 1 (fun z => fderiv ℝ g z (eb i)) := fun i =>
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hlhs : ∫ x, f x * Δ g x ∂volume =
      ∑ i : Fin 3, ∫ x, f x * fderiv ℝ (fun z => fderiv ℝ g z (eb i)) x (eb i) ∂volume := by
    simp_rw [laplacian_eq_sum_second_fderiv hg.contDiffAt, Finset.mul_sum]
    refine integral_fin3_sum fun i => ?_
    exact (hf.continuous.mul
      (((hcont_dg i).continuous_fderiv (by norm_num)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport (hcs_ddg i).mul_left
  have hrhs : ∫ x, Δ f x * g x ∂volume =
      ∑ i : Fin 3, ∫ x, fderiv ℝ (fun z => fderiv ℝ f z (eb i)) x (eb i) * g x ∂volume := by
    simp_rw [laplacian_eq_sum_second_fderiv hf.contDiffAt, Finset.sum_mul]
    refine integral_fin3_sum fun i => ?_
    exact ((((hcont_df i).continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
      hg.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_fderiv_eq_neg (hf.of_le (by norm_num)) (hcont_dg i) (hcs_dg i) i]
  rw [integral_mul_fderiv_eq_neg (hcont_df i) (hg.of_le (by norm_num)) hsupp i]
  simp

/-- Key shell identity: for `u, G, χ` smooth on an open set containing `tsupport (fderiv ℝ χ)`
(captured via `u_ext, G_ext` smooth globally agreeing with `u, G` on the support of `∇χ`),
`∫ u * (Δ χ * G + 2 * ∇χ · ∇G) = ∫ (u * ∇G - G * ∇u) · ∇χ`. -/
private lemma integral_shell_ibp {u G χ : E3 → ℂ}
    (hu : ContDiff ℝ 1 u) (hG : ContDiff ℝ 1 G) (hχ : ContDiff ℝ 2 χ)
    (hsupp : HasCompactSupport (fderiv ℝ χ)) :
    ∫ x : E3, u x * (Δ χ x * G x +
        2 * ∑ i : Fin 3, fderiv ℝ χ x (eb i) * fderiv ℝ G x (eb i)) ∂volume =
      ∫ x : E3, ∑ i : Fin 3,
        (u x * fderiv ℝ G x (eb i) - G x * fderiv ℝ u x (eb i)) * fderiv ℝ χ x (eb i) ∂volume := by
  have hcs_dχ : ∀ i : Fin 3, HasCompactSupport (fun x => fderiv ℝ χ x (eb i)) := fun i =>
    hsupp.comp_left (g := fun L : E3 →L[ℝ] ℂ => L (eb i)) rfl
  have hcont_dχ : ∀ i : Fin 3, ContDiff ℝ 1 (fun x => fderiv ℝ χ x (eb i)) := fun i =>
    (hχ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hdiv0 : ∀ i : Fin 3,
      ∫ x : E3, fderiv ℝ (fun z => u z * G z * fderiv ℝ χ z (eb i)) x (eb i) ∂volume = 0 :=
    fun i => integral_fderiv_basis_eq_zero
      ((hu.mul hG).mul (hcont_dχ i)) (hcs_dχ i).mul_left i
  have hsum_div : ∫ x : E3, ∑ i : Fin 3,
      fderiv ℝ (fun z => u z * G z * fderiv ℝ χ z (eb i)) x (eb i) ∂volume = 0 := by
    rw [integral_fin3_sum]
    · simp [hdiv0]
    · intro i
      have hprod := (hu.mul hG).mul (hcont_dχ i)
      have hcs : HasCompactSupport
          (fun x => fderiv ℝ (fun z => u z * G z * fderiv ℝ χ z (eb i)) x (eb i)) := by
        refine ((hcs_dχ i).mul_left (f := fun z => u z * G z)).mono' fun x hx => ?_
        by_contra hnot
        have hz : (fun z => u z * G z * fderiv ℝ χ z (eb i)) =ᶠ[𝓝 x] 0 := by
          filter_upwards
            [(isClosed_tsupport (fun z => u z * G z * fderiv ℝ χ z (eb i))).isOpen_compl.mem_nhds
              hnot] with z hz
          exact image_eq_zero_of_notMem_tsupport
            (f := fun z => u z * G z * fderiv ℝ χ z (eb i)) hz
        have hdf : fderiv ℝ (fun z => u z * G z * fderiv ℝ χ z (eb i)) x = 0 := by
          rw [hz.fderiv_eq]; simp
        exact hx (by simp [hdf])
      exact ((hprod.continuous_fderiv (by norm_num)).clm_apply
        continuous_const).integrable_of_hasCompactSupport hcs
  have hpt : ∀ x : E3,
      u x * (Δ χ x * G x + 2 * ∑ i : Fin 3, fderiv ℝ χ x (eb i) * fderiv ℝ G x (eb i)) =
        (∑ i : Fin 3, fderiv ℝ (fun z => u z * G z * fderiv ℝ χ z (eb i)) x (eb i)) +
        ∑ i : Fin 3,
          (u x * fderiv ℝ G x (eb i) - G x * fderiv ℝ u x (eb i)) * fderiv ℝ χ x (eb i) := by
    intro x
    rw [laplacian_eq_sum_second_fderiv hχ.contDiffAt, Finset.sum_mul, mul_add,
      Finset.mul_sum, ← mul_assoc (u x) 2, Finset.mul_sum]
    conv_lhs => rw [← Finset.sum_add_distrib]
    conv_rhs => rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdu := (hu.differentiable (by norm_num) x).hasFDerivAt
    have hdG := (hG.differentiable (by norm_num) x).hasFDerivAt
    have hddχ := ((hcont_dχ i).differentiable (by norm_num) x).hasFDerivAt
    have h1 : HasFDerivAt (fun z => u z * G z * fderiv ℝ χ z (eb i)) _ x :=
      (hdu.mul hdG).mul hddχ
    have happ := congrArg (fun L => L (eb i)) h1.fderiv
    simp only [Pi.mul_apply, add_apply, smul_apply,
      smul_eq_mul] at happ
    rw [happ]
    ring
  simp_rw [hpt]
  have hint_a : Integrable (fun x : E3 => ∑ i : Fin 3,
      fderiv ℝ (fun z => u z * G z * fderiv ℝ χ z (eb i)) x (eb i)) volume := by
    refine integrable_fin3_sum fun i => ?_
    have hprod := (hu.mul hG).mul (hcont_dχ i)
    have hcs : HasCompactSupport
        (fun x => fderiv ℝ (fun z => u z * G z * fderiv ℝ χ z (eb i)) x (eb i)) := by
      refine ((hcs_dχ i).mul_left (f := fun z => u z * G z)).mono' fun x hx => ?_
      by_contra hnot
      have hz : (fun z => u z * G z * fderiv ℝ χ z (eb i)) =ᶠ[𝓝 x] 0 := by
        filter_upwards
          [(isClosed_tsupport (fun z => u z * G z * fderiv ℝ χ z (eb i))).isOpen_compl.mem_nhds
            hnot] with z hz
        exact image_eq_zero_of_notMem_tsupport
          (f := fun z => u z * G z * fderiv ℝ χ z (eb i)) hz
      have hdf : fderiv ℝ (fun z => u z * G z * fderiv ℝ χ z (eb i)) x = 0 := by
        rw [hz.fderiv_eq]; simp
      exact hx (by simp [hdf])
    exact ((hprod.continuous_fderiv (by norm_num)).clm_apply
      continuous_const).integrable_of_hasCompactSupport hcs
  have hint_b : Integrable (fun x : E3 => ∑ i : Fin 3,
      (u x * fderiv ℝ G x (eb i) - G x * fderiv ℝ u x (eb i)) * fderiv ℝ χ x (eb i)) volume := by
    refine integrable_fin3_sum fun i => ?_
    have hcont : Continuous (fun x =>
        (u x * fderiv ℝ G x (eb i) - G x * fderiv ℝ u x (eb i)) * fderiv ℝ χ x (eb i)) :=
      ((hu.continuous.mul ((hG.continuous_fderiv (by norm_num)).clm_apply continuous_const)).sub
        (hG.continuous.mul ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const))).mul
        ((hcont_dχ i).continuous)
    exact hcont.integrable_of_hasCompactSupport (hcs_dχ i).mul_left
  rw [integral_add hint_a hint_b, hsum_div, zero_add]

/-! ### Section 2: Radial calculus and derivatives of `G` -/

private noncomputable def greenFun (k : ℝ) (y : E3) (x : E3) : ℂ :=
  Complex.exp (Complex.I * k * ‖x - y‖) / (4 * Real.pi * ‖x - y‖)

private noncomputable def greenRad (k : ℝ) (r : ℝ) : ℂ :=
  Complex.exp (Complex.I * k * r) / (4 * Real.pi * r)

private lemma greenFun_eq_comp (k : ℝ) (y x : E3) : greenFun k y x = greenRad k ‖x - y‖ := rfl

private lemma contDiffOn_greenFun (k : ℝ) (y : E3) : ContDiffOn ℝ ∞ (greenFun k y) {y}ᶜ := by
  intro x hx
  have hxy : x ≠ y := hx
  have hnorm : ContDiffAt ℝ ∞ (fun z : E3 => ‖z - y‖) x :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hxy)
  have hnormC : ContDiffAt ℝ ∞ (fun z : E3 => (‖z - y‖ : ℂ)) x :=
    (Complex.ofRealCLM.contDiff (n := ∞)).contDiffAt.comp x hnorm
  have hnum : ContDiffAt ℝ ∞ (fun z : E3 => Complex.exp (Complex.I * k * ‖z - y‖)) x :=
    ((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).contDiffAt.comp x
      (contDiffAt_const.mul hnormC)
  have hden : ContDiffAt ℝ ∞ (fun z : E3 => (4 * Real.pi : ℂ) * (‖z - y‖ : ℂ)) x :=
    contDiffAt_const.mul hnormC
  have hden_ne : (4 * Real.pi : ℂ) * (‖x - y‖ : ℂ) ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos).ne'
    · exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
  have hdiv : ContDiffAt ℝ ∞ (greenFun k y) x := by
    have hinv : ContDiffAt ℝ ∞ (fun z : E3 => ((4 * Real.pi : ℂ) * (‖z - y‖ : ℂ))⁻¹) x :=
      hden.inv hden_ne
    have hmul := hnum.mul hinv
    refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [greenFun, div_eq_mul_inv, mul_assoc]
  exact hdiv.contDiffWithinAt

private lemma hasDerivAt_greenRad (k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (greenRad k)
      (Complex.I * k * greenRad k r -
        Complex.exp (Complex.I * k * r) / (4 * Real.pi * r ^ 2)) r := by
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
  have hnum : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * k * t))
      (Complex.exp (Complex.I * k * r) * (Complex.I * k)) r := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * k * (t : ℂ)) (Complex.I * k * 1) r :=
      hc.const_mul (Complex.I * k)
    simpa using h1.cexp
  have hden : HasDerivAt (fun t : ℝ => (4 * Real.pi : ℂ) * (t : ℂ)) (4 * Real.pi : ℂ) r := by
    simpa using hc.const_mul (4 * Real.pi : ℂ)
  have hden_ne : (4 * Real.pi : ℂ) * (r : ℂ) ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos).ne'
    · exact Complex.ofReal_ne_zero.mpr hr
  have hdiv : HasDerivAt (greenRad k) _ r :=
    (hnum.div hden hden_ne).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [greenRad, mul_assoc])
  convert hdiv using 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp only [greenRad]
  field_simp [hpi, hrC]

private lemma hasDerivAt_greenRad' (k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt
      (fun t : ℝ =>
        Complex.I * k * greenRad k t - Complex.exp (Complex.I * k * t) / (4 * Real.pi * t ^ 2))
      (-(k : ℂ) ^ 2 * greenRad k r -
        (2 / (r : ℂ)) *
          (Complex.I * k * greenRad k r -
            Complex.exp (Complex.I * k * r) / (4 * Real.pi * r ^ 2))) r := by
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
  have h1 := (hasDerivAt_greenRad k hr).const_mul (Complex.I * k)
  have hnum : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * k * t))
      (Complex.exp (Complex.I * k * r) * (Complex.I * k)) r := by
    have hlin : HasDerivAt (fun t : ℝ => Complex.I * k * (t : ℂ)) (Complex.I * k * 1) r :=
      hc.const_mul (Complex.I * k)
    simpa using hlin.cexp
  have hden : HasDerivAt (fun t : ℝ => (4 * Real.pi : ℂ) * (t : ℂ) ^ 2)
      ((4 * Real.pi : ℂ) * (2 * r)) r := by
    simpa using (hc.pow 2).const_mul (4 * Real.pi : ℂ)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hden_ne : (4 * Real.pi : ℂ) * (r : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hpi) (pow_ne_zero 2 hrC)
  have h2 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * k * t) / (4 * Real.pi * t ^ 2)) _ r :=
    (hnum.div hden hden_ne).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [mul_assoc])
  convert h1.sub h2 using 1
  simp only [greenRad]
  field_simp [hpi, hrC]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma fderiv_comp_norm_sub {g : ℝ → ℂ} {g' : ℂ} {x y : E3} (hxy : x ≠ y)
    (hg : HasDerivAt g g' ‖x - y‖) (v : E3) :
    fderiv ℝ (fun z : E3 => g ‖z - y‖) x v = ((⟪x - y, v⟫ / ‖x - y‖ : ℝ) : ℂ) * g' := by
  have hcomp : HasFDerivAt (fun z : E3 => g ‖z - y‖) _ x :=
    hg.hasFDerivAt.comp x (hasFDerivAt_norm_sub_ne hxy)
  rw [hcomp.fderiv]
  simp [div_eq_inv_mul, Complex.real_smul, inner_sub_left]
  ring

private lemma fderiv_greenFun_apply (k : ℝ) {x y : E3} (hxy : x ≠ y) (v : E3) :
    fderiv ℝ (greenFun k y) x v =
      ((⟪x - y, v⟫ / ‖x - y‖ : ℝ) : ℂ) *
        (Complex.I * k * greenFun k y x -
          Complex.exp (Complex.I * k * ‖x - y‖) / (4 * Real.pi * ‖x - y‖ ^ 2)) :=
  fderiv_comp_norm_sub hxy (hasDerivAt_greenRad k (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))) v

private lemma radial_deriv_greenFun (k : ℝ) {x y : E3} (hxy : x ≠ y) :
    fderiv ℝ (greenFun k y) x ((‖x - y‖⁻¹ : ℝ) • (x - y)) - Complex.I * k * greenFun k y x =
      -Complex.exp (Complex.I * k * ‖x - y‖) / (4 * Real.pi * ‖x - y‖ ^ 2) := by
  rw [fderiv_greenFun_apply k hxy]
  have hr : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have h1 : ⟪x - y, (‖x - y‖⁻¹ : ℝ) • (x - y)⟫ / ‖x - y‖ = 1 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hr]
  rw [h1, Complex.ofReal_one, one_mul]
  ring

private lemma laplacian_comp_norm_sub {g g' : ℝ → ℂ} {g'' : ℂ} {x y : E3} (hxy : x ≠ y)
    (hg : ∀ᶠ r in 𝓝 ‖x - y‖, HasDerivAt g (g' r) r)
    (hg' : HasDerivAt g' g'' ‖x - y‖)
    (hc : ContDiffAt ℝ 2 (fun z : E3 => g ‖z - y‖) x) :
    Δ (fun z : E3 => g ‖z - y‖) x = g'' + (2 / (‖x - y‖ : ℂ)) * g' ‖x - y‖ := by
  rw [laplacian_eq_sum_second_fderiv hc]
  have hr_ne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hrC_ne : (‖x - y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  have hterm : ∀ i : Fin 3,
      fderiv ℝ (fun z => fderiv ℝ (fun w => g ‖w - y‖) z (eb i)) x (eb i) =
        (((x - y) i) ^ 2 / ‖x - y‖ ^ 2 : ℝ) * g'' +
        ((1 / ‖x - y‖ - ((x - y) i) ^ 2 / ‖x - y‖ ^ 3 : ℝ) : ℂ) * g' ‖x - y‖ := by
    intro i
    have hnear : ∀ᶠ z in 𝓝 x, z ≠ y ∧ HasDerivAt g (g' ‖z - y‖) ‖z - y‖ := by
      have h1 : ∀ᶠ z in 𝓝 x, z ≠ y := isOpen_ne.mem_nhds hxy
      have h2 : ∀ᶠ z in 𝓝 x, HasDerivAt g (g' ‖z - y‖) ‖z - y‖ :=
        (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.eventually hg
      exact h1.and h2
    have heq : (fun z => fderiv ℝ (fun w => g ‖w - y‖) z (eb i)) =ᶠ[𝓝 x]
        fun z => (((z - y) i / ‖z - y‖ : ℝ) : ℂ) * g' ‖z - y‖ := by
      filter_upwards [hnear] with z ⟨hzy, hzg⟩
      rw [fderiv_comp_norm_sub hzy hzg (eb i), real_inner_comm, inner_eb]
    rw [heq.fderiv_eq]
    have hcoord : HasFDerivAt (fun z : E3 => (z - y) i)
        (innerSL ℝ (eb i)) x := by
      have h1 : (fun z : E3 => (z - y) i) = fun z : E3 => ⟪eb i, z - y⟫ := by
        funext z; exact (inner_eb (z - y) i).symm
      rw [h1]
      exact (innerSL ℝ (eb i)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
    have hquot : HasFDerivAt (fun z : E3 => (z - y) i / ‖z - y‖)
        ((‖x - y‖⁻¹ : ℝ) • innerSL ℝ (eb i) -
          (((x - y) i / ‖x - y‖ ^ 3 : ℝ)) • innerSL ℝ (x - y)) x := by
      have hinv : HasFDerivAt (fun z : E3 => ‖z - y‖⁻¹) _ x :=
        (hasDerivAt_inv hr_ne).comp_hasFDerivAt x (hasFDerivAt_norm_sub_ne hxy)
      have hmul : HasFDerivAt (fun z : E3 => (z - y) i / ‖z - y‖) _ x :=
        (hcoord.mul hinv).congr_of_eventuallyEq
          (Eventually.of_forall fun z => div_eq_mul_inv _ _)
      convert hmul using 1
      ext v
      simp only [sub_apply, add_apply,
        smul_apply,     innerSL_apply_apply, smul_eq_mul, inner_eb]
      field_simp [hr_ne]
      ring
    have hquotC : HasFDerivAt (fun z : E3 => (((z - y) i / ‖z - y‖ : ℝ) : ℂ))
        (Complex.ofRealCLM.comp
          ((‖x - y‖⁻¹ : ℝ) • innerSL ℝ (eb i) -
            (((x - y) i / ‖x - y‖ ^ 3 : ℝ)) • innerSL ℝ (x - y))) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hquot
    have hg'_comp : HasFDerivAt (fun z : E3 => g' ‖z - y‖)
        (((‖x - y‖⁻¹ : ℝ) • innerSL ℝ (x - y)).smulRight g'') x := by
      have hc' : HasFDerivAt (fun z : E3 => g' ‖z - y‖) _ x :=
        hg'.hasFDerivAt.comp x (hasFDerivAt_norm_sub_ne hxy)
      convert hc' using 1
      ext v
      simp [Complex.real_smul]
      ring
    have hmul : HasFDerivAt (fun z => (((z - y) i / ‖z - y‖ : ℝ) : ℂ) * g' ‖z - y‖) _ x :=
      hquotC.mul hg'_comp
    have happ := congrArg (fun L => L (eb i)) hmul.fderiv
    rw [happ]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul,
      Complex.ofRealCLM_apply, Complex.real_smul]
    have heb_self : ⟪eb i, eb i⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq]
      simp [eb]
    have heb_xy : ⟪x - y, eb i⟫ = (x - y) i := by rw [real_inner_comm, inner_eb]
    rw [heb_self, heb_xy]
    push_cast
    field_simp [hrC_ne]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hs1 : (∑ i : Fin 3, (((x - y) i) ^ 2 / ‖x - y‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have h : ∑ i : Fin 3, ((x - y) i) ^ 2 / ‖x - y‖ ^ 2 = 1 := by
      rw [← Finset.sum_div, sum_sq_coord, div_self (pow_ne_zero 2 hr_ne)]
    exact_mod_cast h
  have hs2 : (∑ i : Fin 3, ((1 / ‖x - y‖ - ((x - y) i) ^ 2 / ‖x - y‖ ^ 3 : ℝ) : ℂ)) =
      2 / (‖x - y‖ : ℂ) := by
    have h : ∑ i : Fin 3, (1 / ‖x - y‖ - ((x - y) i) ^ 2 / ‖x - y‖ ^ 3) = 2 / ‖x - y‖ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div, sum_sq_coord]
      field_simp [hr_ne]
      norm_num
    exact_mod_cast h
  rw [hs1, hs2, one_mul]

private lemma helmholtz_greenFun (k : ℝ) {x y : E3} (hxy : x ≠ y) :
    Δ (greenFun k y) x + (k : ℂ) ^ 2 * greenFun k y x = 0 := by
  have hr_ne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hc : ContDiffAt ℝ 2 (greenFun k y) x :=
    ((contDiffOn_greenFun k y).contDiffAt (isOpen_ne.mem_nhds hxy)).of_le (by norm_num)
  have hg : ∀ᶠ r in 𝓝 ‖x - y‖,
      HasDerivAt (greenRad k)
        (Complex.I * k * greenRad k r -
          Complex.exp (Complex.I * k * r) / (4 * Real.pi * r ^ 2)) r :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds hr_ne) fun r hr => hasDerivAt_greenRad k hr
  have hlap := laplacian_comp_norm_sub hxy hg (hasDerivAt_greenRad' k hr_ne) hc
  rw [show (fun z => greenRad k ‖z - y‖) = greenFun k y from rfl] at hlap
  rw [hlap, greenFun_eq_comp]
  ring

private lemma sommerfeld_bound_greenFun {k : ℝ} (hk : 0 < k) (y : E3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E3, 2 * ‖y‖ + 1 ≤ ‖x‖ →
      ‖fderiv ℝ (greenFun k y) x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * greenFun k y x‖ ≤
        C / ‖x‖ ^ 2 := by
  refine ⟨(2 * |k| * ‖y‖ ^ 2 + 1) / Real.pi, by positivity, fun x hx => ?_⟩
  have hx_pos : 0 < ‖x‖ := by linarith [norm_nonneg y]
  have hxy_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by
    have h1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
    linarith
  have hxy_pos : 0 < ‖x - y‖ := by linarith
  have hxy : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hxy_pos)
  rw [fderiv_greenFun_apply k hxy]
  set r := ‖x - y‖
  set c : ℝ := ⟪x - y, (‖x‖⁻¹ : ℝ) • x⟫ / r
  have hc_nonneg : 0 ≤ c := by
    apply div_nonneg _ hxy_pos.le
    rw [inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq]
    have hcs : ⟪y, x⟫ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
    have : 0 ≤ ‖x‖ ^ 2 - ⟪y, x⟫ := by nlinarith
    exact mul_nonneg (inv_nonneg.mpr hx_pos.le) this
  have hc_le_one : c ≤ 1 := by
    rw [div_le_one hxy_pos]
    have h1 : ⟪x - y, (‖x‖⁻¹ : ℝ) • x⟫ ≤ ‖x - y‖ * ‖(‖x‖⁻¹ : ℝ) • x‖ :=
      real_inner_le_norm _ _
    have h2 : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
    rw [h2, mul_one] at h1
    exact h1
  have h1_sub_c : 1 - c ≤ ‖y‖ ^ 2 / r ^ 2 := by
    have hsq : 1 - c ^ 2 ≤ ‖y‖ ^ 2 / r ^ 2 := by
      have hc_eq : c = ⟪x - y, x⟫ / (r * ‖x‖) := by
        simp only [c, inner_smul_right]; field_simp [hx_pos.ne', hxy_pos.ne']
      rw [hc_eq, div_pow, one_sub_div (by positivity : (r * ‖x‖) ^ 2 ≠ 0)]
      have hnum : (r * ‖x‖) ^ 2 - ⟪x - y, x⟫ ^ 2 ≤ ‖y‖ ^ 2 * ‖x‖ ^ 2 := by
        have hr2 : r ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real x y
        have hin : ⟪x - y, x⟫ = ‖x‖ ^ 2 - ⟪x, y⟫ := by
          rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm]
        rw [mul_pow, hr2, hin]
        nlinarith [sq_nonneg ⟪x, y⟫]
      calc ((r * ‖x‖) ^ 2 - ⟪x - y, x⟫ ^ 2) / (r * ‖x‖) ^ 2
          ≤ (‖y‖ ^ 2 * ‖x‖ ^ 2) / (r * ‖x‖) ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
        _ = ‖y‖ ^ 2 / r ^ 2 := by field_simp [hx_pos.ne', hxy_pos.ne']
    have hfac : 1 - c ≤ (1 - c) * (1 + c) := by nlinarith
    linarith
  have hexp_norm : ‖Complex.exp (Complex.I * k * r)‖ = 1 := by
    rw [Complex.norm_exp]
    have : (Complex.I * k * r).re = 0 := by simp
    simp [this]
  have hG_norm : ‖greenFun k y x‖ = 1 / (4 * Real.pi * r) := by
    change ‖Complex.exp (Complex.I * k * r) / (4 * Real.pi * r)‖ = 1 / (4 * Real.pi * r)
    simp only [norm_div, hexp_norm, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hxy_pos.le]
  have hsplit : (c : ℂ) * (Complex.I * k * greenFun k y x -
      Complex.exp (Complex.I * k * r) / (4 * Real.pi * r ^ 2)) - Complex.I * k * greenFun k y x =
      -((1 - c : ℝ) : ℂ) * (Complex.I * k * greenFun k y x) -
      (c : ℂ) * (Complex.exp (Complex.I * k * r) / (4 * Real.pi * r ^ 2)) := by
    push_cast; ring
  rw [hsplit]
  have htri := norm_sub_le
    (-((1 - c : ℝ) : ℂ) * (Complex.I * k * greenFun k y x))
    ((c : ℂ) * (Complex.exp (Complex.I * k * r) / (4 * Real.pi * r ^ 2)))
  have hterm1 : ‖-((1 - c : ℝ) : ℂ) * (Complex.I * k * greenFun k y x)‖ ≤
      (|k| * ‖y‖ ^ 2) / (4 * Real.pi * r ^ 3) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hG_norm]
    calc (1 - c) * (|k| * (1 / (4 * Real.pi * r)))
        ≤ (‖y‖ ^ 2 / r ^ 2) * (|k| * (1 / (4 * Real.pi * r))) := by gcongr
      _ = (|k| * ‖y‖ ^ 2) / (4 * Real.pi * r ^ 3) := by ring
  have hterm2 : ‖(c : ℂ) * (Complex.exp (Complex.I * k * r) / (4 * Real.pi * r ^ 2))‖ ≤
      1 / (4 * Real.pi * r ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_nonneg, norm_div, hexp_norm,
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hxy_pos.le]
    calc c * (1 / (4 * Real.pi * r ^ 2))
        ≤ 1 * (1 / (4 * Real.pi * r ^ 2)) := by gcongr
      _ = 1 / (4 * Real.pi * r ^ 2) := one_mul _
  have hr_ge_half : (1 / 2 : ℝ) ≤ r := by linarith [norm_nonneg y]
  have hinv_r : 1 / r ≤ 2 / ‖x‖ := by
    rw [div_le_div_iff₀ hxy_pos hx_pos]; linarith
  have hinv_r2 : 1 / r ^ 2 ≤ 4 / ‖x‖ ^ 2 := by
    have := mul_self_le_mul_self (by positivity) hinv_r
    convert this using 1 <;> ring
  have hinv_r3 : 1 / r ^ 3 ≤ 8 / ‖x‖ ^ 2 := by
    have : r ^ 2 ≤ 2 * r ^ 3 := by nlinarith
    have h1 : 1 / r ^ 3 ≤ 2 / r ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hxy_pos 3) (pow_pos hxy_pos 2)]; linarith
    calc 1 / r ^ 3 ≤ 2 / r ^ 2 := h1
      _ = 2 * (1 / r ^ 2) := by ring
      _ ≤ 2 * (4 / ‖x‖ ^ 2) := by linarith
      _ = 8 / ‖x‖ ^ 2 := by ring
  calc ‖-((1 - c : ℝ) : ℂ) * (Complex.I * k * greenFun k y x) -
        (c : ℂ) * (Complex.exp (Complex.I * k * r) / (4 * Real.pi * r ^ 2))‖
      ≤ (|k| * ‖y‖ ^ 2) / (4 * Real.pi * r ^ 3) + 1 / (4 * Real.pi * r ^ 2) :=
        htri.trans (add_le_add hterm1 hterm2)
    _ ≤ ((|k| * ‖y‖ ^ 2) / (4 * Real.pi)) * (8 / ‖x‖ ^ 2) +
        (1 / (4 * Real.pi)) * (4 / ‖x‖ ^ 2) := by
          have ha : (|k| * ‖y‖ ^ 2) / (4 * Real.pi * r ^ 3) =
              (|k| * ‖y‖ ^ 2) / (4 * Real.pi) * (1 / r ^ 3) := by ring
          have hb : 1 / (4 * Real.pi * r ^ 2) = 1 / (4 * Real.pi) * (1 / r ^ 2) := by ring
          rw [ha, hb]; gcongr
    _ = (2 * |k| * ‖y‖ ^ 2 + 1) / Real.pi / ‖x‖ ^ 2 := by ring

/-! ### Section 3: Radial integrals, local integrability, Sommerfeld limit, and `-δ_y` -/

private lemma volume_ball_fin_three_real (x : E3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) = 4 / 3 * Real.pi * r ^ 3 := by
  simp only [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma integral_fun_norm_E3 (f : ℝ → ℂ) :
    ∫ x : E3, f ‖x‖ ∂volume = ((4 * Real.pi : ℝ) : ℂ) * ∫ r in Ioi (0 : ℝ), (r ^ 2 : ℝ) • f r := by
  rw [MeasureTheory.integral_fun_norm_addHaar, finrank_euclideanSpace_fin,
    volume_ball_fin_three_real 0 zero_le_one]
  simp only [Nat.reduceSub, one_pow, mul_one, Complex.real_smul, nsmul_eq_mul]
  push_cast
  ring

private lemma locallyIntegrable_greenFun (k : ℝ) (y : E3) :
    LocallyIntegrable (greenFun k y) volume := by
  have hball : ∀ R : ℝ, 0 < R → IntegrableOn (greenFun k y) (Metric.ball y R) volume := by
    intro R hR
    have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure E3) y
    have hpre : (fun x : E3 => x + y) ⁻¹' Metric.ball y R = Metric.ball 0 R := by
      ext x; simp [Metric.mem_ball, dist_eq_norm]
    have hcomp : IntegrableOn (greenFun k y) (Metric.ball y R) volume ↔
        IntegrableOn (fun x : E3 => greenRad k ‖x‖) (Metric.ball 0 R) volume := by
      have hfun : (greenFun k y ∘ fun x : E3 => x + y) = fun x : E3 => greenRad k ‖x‖ := by
        funext x; simp [greenFun, greenRad]
      rw [← hfun, ← hpre]
      exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.addRight y).measurableEmbedding).symm
    rw [hcomp, MeasureTheory.integrableOn_fun_norm_addHaar volume]
    simp only [finrank_euclideanSpace_fin, Nat.reduceSub]
    have hcont : ContinuousOn (fun r : ℝ => (r ^ 2 : ℝ) • greenRad k r) (Ioo 0 R) := by
      intro r hr
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hden_ne : (4 * Real.pi : ℂ) * (r : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hpi) hr0
      refine ContinuousAt.continuousWithinAt ?_
      simp only [greenRad, Complex.real_smul]
      have h1 : ContinuousAt (fun t : ℝ => ((t ^ 2 : ℝ) : ℂ)) r := by fun_prop
      have h2 : ContinuousAt (fun t : ℝ => Complex.exp (Complex.I * k * t)) r := by fun_prop
      have h3 : ContinuousAt (fun t : ℝ => (4 * Real.pi : ℂ) * (t : ℂ)) r := by fun_prop
      have hdiv : ContinuousAt (fun t : ℝ => Complex.exp (Complex.I * k * t) /
          (4 * Real.pi * t)) r :=
        (h2.div h3 hden_ne).congr (Eventually.of_forall fun t => by simp only [Pi.div_def])
      exact h1.mul hdiv
    refine MeasureTheory.IntegrableOn.of_bound (s := Ioo 0 R) (C := R / (4 * Real.pi)) ?_ ?_ ?_
    · rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    · exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hexp : ‖Complex.exp (Complex.I * k * r)‖ = 1 := by
        rw [Complex.norm_exp]; simp
      simp only [greenRad, norm_smul, Real.norm_of_nonneg (sq_nonneg r), norm_div, hexp,
        norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Real.norm_of_nonneg hr.1.le]
      have hrew : r ^ 2 * (1 / (4 * Real.pi * r)) = r / (4 * Real.pi) := by
        field_simp [hr.1.ne', Real.pi_pos.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_right hr.2.le (by positivity)
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
  refine (hball (‖x - y‖ + 1) (by positivity)).mono_set ?_
  intro z hz
  simp only [Metric.mem_ball, dist_eq_norm] at hz ⊢
  calc ‖z - y‖ = ‖(z - x) + (x - y)‖ := by abel_nf
    _ ≤ ‖z - x‖ + ‖x - y‖ := norm_add_le _ _
    _ < 1 + ‖x - y‖ := by linarith
    _ = ‖x - y‖ + 1 := add_comm _ _

private lemma sommerfeld_tendsto_greenFun {k : ℝ} (hk : 0 < k) (y : E3) :
    Tendsto (fun x : E3 =>
      (‖x‖ : ℂ) * (fderiv ℝ (greenFun k y) x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * greenFun k y x))
      (comap (fun x : E3 => ‖x‖) atTop) (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := sommerfeld_bound_greenFun hk y
  have hlim : Tendsto (fun x : E3 => C / ‖x‖) (comap (fun x : E3 => ‖x‖) atTop) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => C * r⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul C
    have hfun : (fun x : E3 => C / ‖x‖) = (fun r : ℝ => C * r⁻¹) ∘ (fun x : E3 => ‖x‖) := by
      funext x; exact div_eq_mul_inv _ _
    rw [hfun]
    exact h1.comp tendsto_comap
  refine squeeze_zero_norm' ?_ hlim
  have hev : ∀ᶠ x : E3 in comap (fun x : E3 => ‖x‖) atTop, 2 * ‖y‖ + 1 ≤ ‖x‖ :=
    eventually_comap.mpr ((eventually_ge_atTop (2 * ‖y‖ + 1)).mono fun r hr x hx => hx ▸ hr)
  filter_upwards [hev] with x hx
  have hx_pos : 0 < ‖x‖ := by linarith [norm_nonneg y]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
  calc ‖x‖ * ‖fderiv ℝ (greenFun k y) x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * greenFun k y x‖
      ≤ ‖x‖ * (C / ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (hbd x hx) hx_pos.le
    _ = C / ‖x‖ := by field_simp [hx_pos.ne']

private lemma deriv_smoothTransition_nonneg (t : ℝ) : 0 ≤ deriv Real.smoothTransition t :=
  Real.smoothTransition.monotone.deriv_nonneg

private lemma deriv_smoothTransition_eq_zero_of_lt {t : ℝ} (ht : t < 0) :
    deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] 0 :=
    Filter.Eventually.mono (isOpen_Iio.mem_nhds ht) fun s hs =>
      Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
  rw [h.deriv_eq]; simp

private lemma deriv_smoothTransition_eq_zero_of_gt {t : ℝ} (ht : 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] 1 :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun s hs =>
      Real.smoothTransition.one_of_one_le (le_of_lt hs)
  rw [h.deriv_eq]; simp

private lemma deriv_smoothTransition_bdd :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ B := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht0 : t < 0
  · rw [deriv_smoothTransition_eq_zero_of_lt ht0, abs_zero]; exact le_max_right _ _
  · by_cases ht1 : 1 < t
    · rw [deriv_smoothTransition_eq_zero_of_gt ht1, abs_zero]; exact le_max_right _ _
    · push Not at ht0 ht1
      exact (Real.norm_eq_abs _ ▸ hB t ⟨ht0, ht1⟩).trans (le_max_left _ _)

private noncomputable def etaInner (y : E3) (ε : ℝ) (x : E3) : ℂ :=
  (Real.smoothTransition (‖x - y‖ / ε - 1) : ℂ)

private lemma contDiff_etaInner (y : E3) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (etaInner y ε) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hlt : ‖x - y‖ < ε
  · have hopen : IsOpen {z : E3 | ‖z - y‖ < ε} :=
      isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
    have heq : etaInner y ε =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hlt] with z hz
      have hle : ‖z - y‖ / ε - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ hε, one_mul]; exact hz.le
      simp [etaInner, Real.smoothTransition.zero_of_nonpos hle]
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · push Not at hlt
    have hxy : x ≠ y := by
      intro h; subst h; simp at hlt; linarith
    have hnorm : ContDiffAt ℝ ∞ (fun z : E3 => ‖z - y‖) x :=
      (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hxy)
    have harg : ContDiffAt ℝ ∞ (fun z : E3 => ‖z - y‖ / ε - 1) x :=
      (hnorm.div_const ε).sub contDiffAt_const
    have hst : ContDiffAt ℝ ∞ (fun z : E3 => Real.smoothTransition (‖z - y‖ / ε - 1)) x :=
      (Real.smoothTransition.contDiffAt (n := (⊤ : ℕ∞))).comp x harg
    exact (Complex.ofRealCLM.contDiff (n := ∞)).contDiffAt.comp x hst

private lemma etaInner_eq_zero_of_le {y x : E3} {ε : ℝ} (hε : 0 < ε) (hx : ‖x - y‖ ≤ ε) :
    etaInner y ε x = 0 := by
  have hle : ‖x - y‖ / ε - 1 ≤ 0 := by rw [sub_nonpos, div_le_iff₀ hε, one_mul]; exact hx
  simp [etaInner, Real.smoothTransition.zero_of_nonpos hle]

private lemma etaInner_eq_one_of_le {y x : E3} {ε : ℝ} (hε : 0 < ε) (hx : 2 * ε ≤ ‖x - y‖) :
    etaInner y ε x = 1 := by
  have hge : 1 ≤ ‖x - y‖ / ε - 1 := by
    rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hε]; exact hx
  simp [etaInner, Real.smoothTransition.one_of_one_le hge]

private lemma norm_etaInner_le (y : E3) (ε : ℝ) (x : E3) : ‖etaInner y ε x‖ ≤ 1 := by
  simp only [etaInner, Complex.norm_real,
    Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private lemma fderiv_etaInner_eq_zero_of_lt {y x : E3} {ε : ℝ} (hε : 0 < ε) (hx : ‖x - y‖ < ε) :
    fderiv ℝ (etaInner y ε) x = 0 := by
  have hopen : IsOpen {z : E3 | ‖z - y‖ < ε} :=
    isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
  have heq : etaInner y ε =ᶠ[𝓝 x] 0 :=
    Filter.Eventually.mono (hopen.mem_nhds hx) fun z hz => etaInner_eq_zero_of_le hε hz.le
  rw [heq.fderiv_eq]; simp

private lemma fderiv_etaInner_eq_zero_of_gt {y x : E3} {ε : ℝ} (hε : 0 < ε)
    (hx : 2 * ε < ‖x - y‖) : fderiv ℝ (etaInner y ε) x = 0 := by
  have hopen : IsOpen {z : E3 | 2 * ε < ‖z - y‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  have heq : etaInner y ε =ᶠ[𝓝 x] 1 :=
    Filter.Eventually.mono (hopen.mem_nhds hx) fun z hz => etaInner_eq_one_of_le hε hz.le
  rw [heq.fderiv_eq]; simp

private lemma hasCompactSupport_fderiv_etaInner (y : E3) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (fderiv ℝ (etaInner y ε)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y (2 * ε)) ?_
  intro x hx
  simp only [Metric.mem_closedBall, dist_eq_norm]
  by_contra hgt
  push Not at hgt
  exact hx (fderiv_etaInner_eq_zero_of_gt hε hgt)

private lemma fderiv_etaInner_apply {y x : E3} {ε : ℝ} (_hε : 0 < ε) (hxy : x ≠ y) (v : E3) :
    fderiv ℝ (etaInner y ε) x v =
      ((⟪x - y, v⟫ / ‖x - y‖ * (deriv Real.smoothTransition (‖x - y‖ / ε - 1) / ε) : ℝ) : ℂ) := by
  have hst : HasDerivAt (fun r : ℝ => (Real.smoothTransition (r / ε - 1) : ℂ))
      ((deriv Real.smoothTransition (‖x - y‖ / ε - 1) / ε : ℝ) : ℂ) ‖x - y‖ := by
    have harg : HasDerivAt (fun r : ℝ => r / ε - 1) (1 / ε) ‖x - y‖ :=
      ((hasDerivAt_id ‖x - y‖).div_const ε).sub_const 1
    have hd_st : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (‖x - y‖ / ε - 1))
        (‖x - y‖ / ε - 1) :=
      ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
        (‖x - y‖ / ε - 1)).hasDerivAt
    have hcomp := hd_st.comp ‖x - y‖ harg
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ‖x - y‖ hcomp
    exact h1.congr_deriv (by simp [div_eq_mul_inv])
  have hf := fderiv_comp_norm_sub hxy hst v
  change fderiv ℝ (fun z : E3 => (Real.smoothTransition (‖z - y‖ / ε - 1) : ℂ)) x v = _
  rw [hf]
  push_cast; ring

private lemma norm_exp_I_mul_sub_one_le (t : ℝ) : ‖Complex.exp (Complex.I * t) - 1‖ ≤ |t| := by
  have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * r))
      (Complex.I * Complex.exp (Complex.I * s)) s := fun s => by
    have h1 : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) (Complex.I * 1) s :=
      Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
    simpa [mul_comm] using h1.cexp
  have hbd : ∀ s : ℝ, ‖Complex.I * Complex.exp (Complex.I * s)‖ ≤ 1 := fun s => by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]; simp
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun s _ => (hd s).differentiableAt)
    (fun s _ => by rw [(hd s).deriv]; exact hbd s) convex_univ (mem_univ 0) (mem_univ t)
  simpa [Real.norm_eq_abs] using hmvt

private lemma inner_shell_limit (k : ℝ) (y : E3) {φ : E3 → ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hφ : ContDiffOn ℝ 2 φ (Metric.ball y R₀)) :
    Tendsto
      (fun n : ℕ =>
        let ε : ℝ := R₀ / (4 * ((n : ℝ) + 1))
        ∫ x : E3, ∑ i : Fin 3,
          (φ x * fderiv ℝ (greenFun k y) x (eb i) - greenFun k y x * fderiv ℝ φ x (eb i)) *
            fderiv ℝ (etaInner y ε) x (eb i) ∂volume)
      atTop (𝓝 (-φ y)) := by
  obtain ⟨B, hB0, hB⟩ := deriv_smoothTransition_bdd
  -- Bound `‖fderiv ℝ φ‖` on `closedBall y (R₀ / 2) ⊆ ball y R₀`
  have hsub : Metric.closedBall y (R₀ / 2) ⊆ Metric.ball y R₀ := by
    intro z hz; simp only [Metric.mem_closedBall, Metric.mem_ball] at hz ⊢; linarith
  have hcont_df : ContinuousOn (fderiv ℝ φ) (Metric.closedBall y (R₀ / 2)) := by
    have h1 : ContinuousOn (fderiv ℝ φ) (Metric.ball y R₀) := by
      intro z hz
      have hc2 : ContDiffAt ℝ 2 φ z := hφ.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
      exact (hc2.fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
    exact h1.mono hsub
  obtain ⟨M, hM⟩ := (isCompact_closedBall y (R₀ / 2)).exists_bound_of_continuousOn hcont_df
  set M' := max M 0
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hM'_bd : ∀ z ∈ Metric.closedBall y (R₀ / 2), ‖fderiv ℝ φ z‖ ≤ M' := fun z hz =>
    (hM z hz).trans (le_max_left _ _)
  have hlip : ∀ z ∈ Metric.closedBall y (R₀ / 2), ‖φ z - φ y‖ ≤ M' * ‖z - y‖ := by
    intro z hz
    have hdiff : ∀ w ∈ Metric.closedBall y (R₀ / 2), DifferentiableAt ℝ φ w := fun w hw =>
      (hφ.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub hw))).differentiableAt (by norm_num)
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      hdiff hM'_bd (convex_closedBall y (R₀ / 2)) (Metric.mem_closedBall_self (by positivity)) hz
    simpa [dist_eq_norm] using hmvt
  -- For each `n`, split the integrand into `-φ y * radial_main + remainder`
  set C_rem : ℝ := B * ((2 * |k| * ‖φ y‖ + |k| * M' * R₀ + 2 * M') / (4 * Real.pi))
  have hC_rem : 0 ≤ C_rem := by positivity
  have hlim_rem : Tendsto (fun n : ℕ =>
      C_rem * (32 / 3 * Real.pi) * (R₀ / (4 * ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => R₀ / (4 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ => 4 * ((n : ℝ) + 1)) atTop atTop :=
        (tendsto_atTop_add_const_right atTop (1 : ℝ)
          (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (by norm_num)
      exact (tendsto_const_nhds (x := R₀)).div_atTop hden
    have h2 := h1.const_mul (C_rem * (32 / 3 * Real.pi))
    simpa [mul_zero] using h2
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [(Metric.tendsto_nhds.mp hlim_rem) δ hδ] with n hn
  set ε : ℝ := R₀ / (4 * ((n : ℝ) + 1))
  have hε : 0 < ε := by positivity
  have h2ε_le : 2 * ε ≤ R₀ / 2 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : 2 * (R₀ / (4 * ((n : ℝ) + 1))) = R₀ / (2 * ((n : ℝ) + 1)) := by field_simp; ring
    rw [show 2 * ε = R₀ / (2 * ((n : ℝ) + 1)) from h2]
    exact div_le_div_of_nonneg_left hR₀.le (by positivity) (by linarith)
  -- Radial main term `mainFun`
  let mainRad : ℝ → ℂ := fun r =>
    -φ y * ((deriv Real.smoothTransition (r / ε - 1) / (4 * Real.pi * r ^ 2 * ε) : ℝ) : ℂ)
  let mainFun : E3 → ℂ := fun x => mainRad ‖x - y‖
  have hmain_int : ∫ x : E3, mainFun x ∂volume = -φ y := by
    have hshift : ∫ x : E3, mainFun x ∂volume = ∫ x : E3, mainRad ‖x‖ ∂volume := by
      simpa [mainFun] using integral_sub_right_eq_self (fun x : E3 => mainRad ‖x‖) y
    rw [hshift, integral_fun_norm_E3]
    have hIoi : ∫ r in Ioi (0 : ℝ), (r ^ 2 : ℝ) • mainRad r =
        -φ y * ((1 / (4 * Real.pi) : ℝ) : ℂ) := by
      have heq_Ioi : Set.EqOn (fun r : ℝ => (r ^ 2 : ℝ) • mainRad r)
          (Set.indicator (Ioc ε (2 * ε))
            (fun r : ℝ => -φ y * ((1 / (4 * Real.pi) : ℝ) : ℂ) *
              ((deriv Real.smoothTransition (r / ε - 1) / ε : ℝ) : ℂ))) (Ioi 0) := by
        intro r (hr : 0 < r)
        have hr0 : r ≠ 0 := hr.ne'
        by_cases hmem : r ∈ Ioc ε (2 * ε)
        · simp only [Set.indicator_of_mem hmem, mainRad, Complex.real_smul]
          push_cast
          field_simp [hr0, Real.pi_pos.ne', hε.ne']
        · simp only [Set.indicator_of_notMem hmem, mainRad, Complex.real_smul]
          have hdz : deriv Real.smoothTransition (r / ε - 1) = 0 := by
            simp only [mem_Ioc, not_and_or, not_le, not_lt] at hmem
            rcases hmem with hle | hgt
            · by_cases hlt : r < ε
              · exact deriv_smoothTransition_eq_zero_of_lt
                  (by rw [sub_neg, div_lt_iff₀ hε, one_mul]; exact hlt)
              · have heq : r = ε := le_antisymm hle (not_lt.mp hlt)
                subst heq
                have h0 : ε / ε - 1 = 0 := by rw [div_self hε.ne', sub_self]
                rw [h0]
                have hcont : Continuous (deriv Real.smoothTransition) :=
                  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
                have hlim0 : Tendsto (deriv Real.smoothTransition) (𝓝[<] 0)
                    (𝓝 (deriv Real.smoothTransition 0)) :=
                  hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
                have hlim_zero : Tendsto (deriv Real.smoothTransition) (𝓝[<] 0) (𝓝 0) :=
                  tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht =>
                    (deriv_smoothTransition_eq_zero_of_lt ht).symm)
                exact tendsto_nhds_unique hlim0 hlim_zero
            · exact deriv_smoothTransition_eq_zero_of_gt (by
                rw [lt_sub_iff_add_lt, one_add_one_eq_two, lt_div_iff₀ hε]; exact hgt)
          simp [hdz]
      rw [setIntegral_congr_fun measurableSet_Ioi heq_Ioi,
        setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (fun r (hr : r ∈ Ioc ε (2 * ε)) => lt_trans hε hr.1)]
      rw [← intervalIntegral.integral_of_le (by linarith : ε ≤ 2 * ε)]
      simp_rw [intervalIntegral.integral_const_mul]
      have hftc :
          ∫ r in ε..(2 * ε), ((deriv Real.smoothTransition (r / ε - 1) / ε : ℝ) : ℂ) = 1 := by
        have hre : ∫ r in ε..(2 * ε), deriv Real.smoothTransition (r / ε - 1) / ε = 1 := by
          have hd : ∀ r ∈ uIcc ε (2 * ε),
              HasDerivAt (fun t : ℝ => Real.smoothTransition (t / ε - 1))
                (deriv Real.smoothTransition (r / ε - 1) / ε) r := fun r _ => by
            have harg : HasDerivAt (fun t : ℝ => t / ε - 1) (1 / ε) r :=
              ((hasDerivAt_id r).div_const ε).sub_const 1
            have hc := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
              (r / ε - 1)).hasDerivAt.comp r harg
            exact hc.congr_deriv (by ring)
          have hint : IntervalIntegrable
              (fun r : ℝ => deriv Real.smoothTransition (r / ε - 1) / ε) volume ε (2 * ε) := by
            have hcont : Continuous (fun r : ℝ => deriv Real.smoothTransition (r / ε - 1) / ε) :=
              ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
                ((continuous_id.div_const ε).sub continuous_const) |>.div_const ε
            exact hcont.intervalIntegrable _ _
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
          have h1 : 2 * ε / ε - 1 = 1 := by field_simp [hε.ne']; ring
          have h0 : ε / ε - 1 = 0 := by field_simp [hε.ne']; ring
          rw [h1, h0, Real.smoothTransition.one, Real.smoothTransition.zero, sub_zero]
        rw [intervalIntegral.integral_ofReal, hre, Complex.ofReal_one]
      rw [hftc, mul_one]
    rw [hIoi]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    push_cast
    field_simp [hpi]
  -- Remainder bound
  let fullFun : E3 → ℂ := fun x => ∑ i : Fin 3,
    (φ x * fderiv ℝ (greenFun k y) x (eb i) - greenFun k y x * fderiv ℝ φ x (eb i)) *
      fderiv ℝ (etaInner y ε) x (eb i)
  have hfull_int : Integrable fullFun volume := by
    refine integrable_fin3_sum fun i => ?_
    have hsupp_i : HasCompactSupport (fun x => fderiv ℝ (etaInner y ε) x (eb i)) :=
      (hasCompactSupport_fderiv_etaInner y hε).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (eb i)) rfl
    have hcont : Continuous (fun x =>
        (φ x * fderiv ℝ (greenFun k y) x (eb i) - greenFun k y x * fderiv ℝ φ x (eb i)) *
          fderiv ℝ (etaInner y ε) x (eb i)) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hlt : ‖x - y‖ < ε
      · have hopen : IsOpen {z : E3 | ‖z - y‖ < ε} :=
          isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
        have heq : (fun z =>
            (φ z * fderiv ℝ (greenFun k y) z (eb i) - greenFun k y z * fderiv ℝ φ z (eb i)) *
              fderiv ℝ (etaInner y ε) z (eb i)) =ᶠ[𝓝 x] 0 :=
          Filter.Eventually.mono (hopen.mem_nhds hlt) fun z hz => by
            simp [fderiv_etaInner_eq_zero_of_lt hε hz]
        exact continuousAt_const.congr heq.symm
      · push Not at hlt
        by_cases hgt : 2 * ε < ‖x - y‖
        · have hopen : IsOpen {z : E3 | 2 * ε < ‖z - y‖} :=
            isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
          have heq : (fun z =>
              (φ z * fderiv ℝ (greenFun k y) z (eb i) - greenFun k y z * fderiv ℝ φ z (eb i)) *
                fderiv ℝ (etaInner y ε) z (eb i)) =ᶠ[𝓝 x] 0 :=
            Filter.Eventually.mono (hopen.mem_nhds hgt) fun z hz => by
              simp [fderiv_etaInner_eq_zero_of_gt hε hz]
          exact continuousAt_const.congr heq.symm
        · push Not at hgt
          have hxy : x ≠ y := fun h => by subst h; simp at hlt; linarith
          have hx_ball : x ∈ Metric.ball y R₀ := by
            simp only [Metric.mem_ball, dist_eq_norm]; linarith
          have hφc := hφ.contDiffAt (Metric.isOpen_ball.mem_nhds hx_ball)
          have hGc := (contDiffOn_greenFun k y).contDiffAt (isOpen_ne.mem_nhds hxy)
          have hηc := (contDiff_etaInner y hε).contDiffAt (x := x)
          have h1 : ContinuousAt (fun z => fderiv ℝ (greenFun k y) z (eb i)) x :=
            ((hGc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m := 0)
              (by norm_num)).continuousAt.clm_apply continuousAt_const
          have h2 : ContinuousAt (fun z => fderiv ℝ φ z (eb i)) x :=
            (hφc.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const
          have h3 : ContinuousAt (fun z => fderiv ℝ (etaInner y ε) z (eb i)) x :=
            ((hηc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m := 0)
              (by norm_num)).continuousAt.clm_apply continuousAt_const
          exact ((hφc.continuousAt.mul h1).sub (hGc.continuousAt.mul h2)).mul h3
    exact hcont.integrable_of_hasCompactSupport hsupp_i.mul_left
  have hmain_int' : Integrable mainFun volume := by
    have hcont : Continuous mainFun := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hlt : ‖x - y‖ < ε
      · have hopen : IsOpen {z : E3 | ‖z - y‖ < ε} :=
          isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
        have heq : mainFun =ᶠ[𝓝 x] 0 :=
          Filter.Eventually.mono (hopen.mem_nhds hlt) fun z hz => by
            simp [mainFun, mainRad, deriv_smoothTransition_eq_zero_of_lt
              (by rw [sub_neg, div_lt_iff₀ hε, one_mul]; exact hz)]
        exact continuousAt_const.congr heq.symm
      · push Not at hlt
        have hxy : x ≠ y := fun h => by subst h; simp at hlt; linarith
        have hr0 : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
        have h1 : ContinuousAt (fun z : E3 => deriv Real.smoothTransition (‖z - y‖ / ε - 1)) x :=
          (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
            (((continuous_norm.comp (continuous_id.sub continuous_const)).div_const ε).sub
              continuous_const)).continuousAt
        have h2 : ContinuousAt (fun z : E3 => 4 * Real.pi * ‖z - y‖ ^ 2 * ε) x := by fun_prop
        have hden : 4 * Real.pi * ‖x - y‖ ^ 2 * ε ≠ 0 := by positivity
        exact continuousAt_const.mul
          (Complex.ofRealCLM.continuous.continuousAt.comp (h1.div h2 hden))
    have hcs : HasCompactSupport mainFun := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y (2 * ε)) ?_
      intro x hx
      simp only [Metric.mem_closedBall, dist_eq_norm]
      by_contra hgt
      push Not at hgt
      have hdz : deriv Real.smoothTransition (‖x - y‖ / ε - 1) = 0 :=
        deriv_smoothTransition_eq_zero_of_gt (by
          rw [lt_sub_iff_add_lt, one_add_one_eq_two, lt_div_iff₀ hε]; exact hgt)
      exact hx (by simp [mainFun, mainRad, hdz])
    exact hcont.integrable_of_hasCompactSupport hcs
  have hdiff_eq : dist (∫ x : E3, fullFun x ∂volume) (-φ y) =
      ‖∫ x : E3, (fullFun x - mainFun x) ∂volume‖ := by
    rw [dist_eq_norm, ← hmain_int, ← integral_sub hfull_int hmain_int']
  rw [hdiff_eq]
  -- Pointwise bound on `fullFun x - mainFun x`
  have hrem_zero : ∀ x : E3, x ∉ Metric.ball y (2 * ε) → fullFun x - mainFun x = 0 := by
    intro x hx
    simp only [Metric.mem_ball, dist_eq_norm, not_lt] at hx
    have hdz : deriv Real.smoothTransition (‖x - y‖ / ε - 1) = 0 := by
      by_cases hgt : 2 * ε < ‖x - y‖
      · exact deriv_smoothTransition_eq_zero_of_gt (by
          rw [lt_sub_iff_add_lt, one_add_one_eq_two, lt_div_iff₀ hε]; exact hgt)
      · have heq : ‖x - y‖ = 2 * ε := le_antisymm (not_lt.mp hgt) hx
        rw [heq, show 2 * ε / ε - 1 = 1 by field_simp [hε.ne']; ring]
        have hcont : Continuous (deriv Real.smoothTransition) :=
          (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
        have hlim1 : Tendsto (deriv Real.smoothTransition) (𝓝[>] 1)
            (𝓝 (deriv Real.smoothTransition 1)) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim_zero : Tendsto (deriv Real.smoothTransition) (𝓝[>] 1) (𝓝 0) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht =>
            (deriv_smoothTransition_eq_zero_of_gt ht).symm)
        exact tendsto_nhds_unique hlim1 hlim_zero
    have hxy : x ≠ y := fun h => by subst h; simp at hx; linarith
    have hdη : ∀ i : Fin 3, fderiv ℝ (etaInner y ε) x (eb i) = 0 := fun i => by
      rw [fderiv_etaInner_apply hε hxy, hdz]; simp
    simp [fullFun, mainFun, mainRad, hdη, hdz]
  have hrem_bd : ∀ x ∈ Metric.ball y (2 * ε), ‖fullFun x - mainFun x‖ ≤ C_rem / ε ^ 2 := by
    intro x hx
    simp only [Metric.mem_ball, dist_eq_norm] at hx
    by_cases hlt : ‖x - y‖ < ε
    · have hdz : deriv Real.smoothTransition (‖x - y‖ / ε - 1) = 0 :=
        deriv_smoothTransition_eq_zero_of_lt (by rw [sub_neg, div_lt_one hε]; exact hlt)
      have hdη : ∀ i : Fin 3, fderiv ℝ (etaInner y ε) x (eb i) = 0 := fun i => by
        rw [fderiv_etaInner_eq_zero_of_lt hε hlt]; simp
      have hzero : fullFun x - mainFun x = 0 := by
        simp [fullFun, mainFun, mainRad, hdη, hdz]
      rw [hzero, norm_zero]
      positivity
    · push Not at hlt
      have hxy : x ≠ y := fun h => by subst h; simp at hlt; linarith
      set r := ‖x - y‖
      have hr_pos : 0 < r := lt_of_lt_of_le hε hlt
      -- Simplify `fullFun x`
      have hfull_x : fullFun x =
          ((deriv Real.smoothTransition (r / ε - 1) / ε : ℝ) : ℂ) *
            (φ x * (Complex.I * k * greenFun k y x -
                Complex.exp (Complex.I * k * r) / (4 * Real.pi * r ^ 2)) -
              greenFun k y x * fderiv ℝ φ x ((r⁻¹ : ℝ) • (x - y))) := by
        simp only [fullFun]
        have hterm : ∀ i : Fin 3,
            (φ x * fderiv ℝ (greenFun k y) x (eb i) - greenFun k y x * fderiv ℝ φ x (eb i)) *
              fderiv ℝ (etaInner y ε) x (eb i) =
            ((deriv Real.smoothTransition (r / ε - 1) / ε : ℝ) : ℂ) *
              (φ x * (((((x - y) i) ^ 2 / r ^ 2 : ℝ) : ℂ) *
                  (Complex.I * k * greenFun k y x -
                    Complex.exp (Complex.I * k * r) / (4 * Real.pi * r ^ 2))) -
                greenFun k y x * ((((x - y) i / r : ℝ) : ℂ) * fderiv ℝ φ x (eb i))) := by
          intro i
          rw [fderiv_greenFun_apply k hxy (eb i), fderiv_etaInner_apply hε hxy (eb i),
            real_inner_comm, inner_eb]
          push_cast; ring
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul]
        have hs1 : (∑ i : Fin 3, ((((x - y) i) ^ 2 / r ^ 2 : ℝ) : ℂ)) = 1 := by
          have h : ∑ i : Fin 3, ((x - y) i) ^ 2 / r ^ 2 = 1 := by
            rw [← Finset.sum_div, sum_sq_coord, div_self (pow_ne_zero 2 hr_pos.ne')]
          exact_mod_cast h
        have hs2 : ∑ i : Fin 3, ((((x - y) i / r : ℝ) : ℂ) * fderiv ℝ φ x (eb i)) =
            fderiv ℝ φ x ((r⁻¹ : ℝ) • (x - y)) := by
          have hdecomp : (r⁻¹ : ℝ) • (x - y) = ∑ i : Fin 3, ((x - y) i / r) • eb i := by
            ext j
            simp [eb, EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply,
              div_eq_inv_mul]
          rw [hdecomp, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, Complex.real_smul]
        rw [hs1, one_mul, hs2]
      have hdiff_x : fullFun x - mainFun x =
          ((deriv Real.smoothTransition (r / ε - 1) / ε : ℝ) : ℂ) *
            (φ x * (Complex.I * k * greenFun k y x) -
              (φ x - φ y) * (Complex.exp (Complex.I * k * r) / (4 * Real.pi * r ^ 2)) -
              φ y * ((Complex.exp (Complex.I * k * r) - 1) / (4 * Real.pi * r ^ 2)) -
              greenFun k y x * fderiv ℝ φ x ((r⁻¹ : ℝ) • (x - y))) := by
        change fullFun x - mainRad r = _
        rw [hfull_x]
        simp only [mainRad]
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
        push_cast
        field_simp [hrC, hpiC, hεC]
        ring
      rw [hdiff_x, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hε]
      have hx_cb : x ∈ Metric.closedBall y (R₀ / 2) := by
        simp only [Metric.mem_closedBall, dist_eq_norm]; linarith
      have hφ_sub : ‖φ x - φ y‖ ≤ M' * r := hlip x hx_cb
      have hφ_x_bd : ‖φ x‖ ≤ ‖φ y‖ + M' * r := by
        calc ‖φ x‖ = ‖φ y + (φ x - φ y)‖ := by abel_nf
          _ ≤ ‖φ y‖ + ‖φ x - φ y‖ := norm_add_le _ _
          _ ≤ ‖φ y‖ + M' * r := by linarith
      have hexp1 : ‖Complex.exp (Complex.I * k * r)‖ = 1 := by
        rw [Complex.norm_exp]; simp
      have hexp_sub : ‖Complex.exp (Complex.I * k * r) - 1‖ ≤ |k| * r := by
        have h1 : Complex.I * (k : ℂ) * (r : ℂ) = Complex.I * ((k * r : ℝ) : ℂ) := by
          push_cast; ring
        rw [h1]
        simpa [abs_mul, abs_of_pos hr_pos] using norm_exp_I_mul_sub_one_le (k * r)
      have hG_bd : ‖greenFun k y x‖ ≤ 1 / (4 * Real.pi * ε) := by
        have hGn : ‖greenFun k y x‖ = 1 / (4 * Real.pi * r) := by
          change ‖Complex.exp (Complex.I * k * r) / (4 * Real.pi * r)‖ = 1 / (4 * Real.pi * r)
          simp only [norm_div, hexp1, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hr_pos.le]
        rw [hGn]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [Real.pi_pos])
      have hG_r : ‖greenFun k y x‖ = 1 / (4 * Real.pi * r) := by
        change ‖Complex.exp (Complex.I * k * r) / (4 * Real.pi * r)‖ = 1 / (4 * Real.pi * r)
        simp only [norm_div, hexp1, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hr_pos.le]
      have ht1 : ‖φ x * (Complex.I * k * greenFun k y x)‖ ≤
          (|k| * ‖φ y‖ + |k| * M' * r) / (4 * Real.pi * r) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, hG_r]
        calc ‖φ x‖ * (|k| * (1 / (4 * Real.pi * r)))
            ≤ (‖φ y‖ + M' * r) * (|k| * (1 / (4 * Real.pi * r))) := by gcongr
          _ = (|k| * ‖φ y‖ + |k| * M' * r) / (4 * Real.pi * r) := by ring
      have ht1' : ‖φ x * (Complex.I * k * greenFun k y x)‖ ≤
          (|k| * ‖φ y‖) / (4 * Real.pi * ε) + (|k| * M') / (4 * Real.pi) := by
        refine ht1.trans ?_
        have h1 : (|k| * ‖φ y‖ + |k| * M' * r) / (4 * Real.pi * r) =
            (|k| * ‖φ y‖) / (4 * Real.pi * r) + (|k| * M') / (4 * Real.pi) := by
          field_simp [hr_pos.ne', Real.pi_pos.ne']
        rw [h1]
        gcongr
      -- Even simpler: bound `|k| * M' * r`? Wait: `|k| * M' / (4π)` doesn't have `1/ε`!
      -- Let's keep `1 / ε` on every term cleanly:
      -- Wait: `|k| * ‖φ y‖ / (4π ε)` + `M' / (4π ε)` — where did `|k| * M'` go?
      -- In `ht1`: `‖φ x‖ = ‖φ y + (φ x - φ y)‖`, and `|k| * M' ≤ |k| * M' * (R₀ / ε)`?
      -- Better: bound `‖φ x‖` directly on `closedBall y (R₀ / 2)` by a constant `M₀`!
      -- Wait: we ALREADY have `‖φ x‖ ≤ ‖φ y‖ + M' * R₀`!
      have ht2 : ‖(φ x - φ y) * (Complex.exp (Complex.I * k * r) / (4 * Real.pi * r ^ 2))‖ ≤
          M' / (4 * Real.pi * ε) := by
        rw [norm_mul, norm_div, hexp1, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le]
        calc ‖φ x - φ y‖ * (1 / (4 * Real.pi * r ^ 2))
            ≤ (M' * r) * (1 / (4 * Real.pi * r ^ 2)) := by gcongr
          _ = M' / (4 * Real.pi * r) := by field_simp [hr_pos.ne', Real.pi_pos.ne']
          _ ≤ M' / (4 * Real.pi * ε) := by gcongr
      have ht3 : ‖φ y * ((Complex.exp (Complex.I * k * r) - 1) / (4 * Real.pi * r ^ 2))‖ ≤
          (|k| * ‖φ y‖) / (4 * Real.pi * ε) := by
        rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le]
        calc ‖φ y‖ * (‖Complex.exp (Complex.I * k * r) - 1‖ / (4 * Real.pi * r ^ 2))
            ≤ ‖φ y‖ * ((|k| * r) / (4 * Real.pi * r ^ 2)) := by gcongr
          _ = (|k| * ‖φ y‖) / (4 * Real.pi * r) := by field_simp [hr_pos.ne', Real.pi_pos.ne']
          _ ≤ (|k| * ‖φ y‖) / (4 * Real.pi * ε) := by gcongr
      have ht4 : ‖greenFun k y x * fderiv ℝ φ x ((r⁻¹ : ℝ) • (x - y))‖ ≤
          M' / (4 * Real.pi * ε) := by
        rw [norm_mul]
        have hunit : ‖(r⁻¹ : ℝ) • (x - y)‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
        have hdf_bd : ‖fderiv ℝ φ x ((r⁻¹ : ℝ) • (x - y))‖ ≤ M' := by
          calc ‖fderiv ℝ φ x ((r⁻¹ : ℝ) • (x - y))‖
              ≤ ‖fderiv ℝ φ x‖ * ‖(r⁻¹ : ℝ) • (x - y)‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ φ x‖ := by rw [hunit, mul_one]
            _ ≤ M' := hM'_bd x hx_cb
        calc ‖greenFun k y x‖ * ‖fderiv ℝ φ x ((r⁻¹ : ℝ) • (x - y))‖
            ≤ (1 / (4 * Real.pi * ε)) * M' := by gcongr
          _ = M' / (4 * Real.pi * ε) := by ring
      have hsub1 : (|k| * M') / (4 * Real.pi) ≤ (|k| * M' * R₀) / (4 * Real.pi * ε) := by
        have hε_le_R₀ : ε ≤ R₀ := by linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hnn : 0 ≤ |k| * M' * (4 * Real.pi) := by positivity
        nlinarith
      have hsum_bd : ‖φ x * (Complex.I * k * greenFun k y x) -
          (φ x - φ y) * (Complex.exp (Complex.I * k * r) / (4 * Real.pi * r ^ 2)) -
          φ y * ((Complex.exp (Complex.I * k * r) - 1) / (4 * Real.pi * r ^ 2)) -
          greenFun k y x * fderiv ℝ φ x ((r⁻¹ : ℝ) • (x - y))‖ ≤
          (2 * |k| * ‖φ y‖ + |k| * M' * R₀ + 2 * M') / (4 * Real.pi * ε) := by
        have htri1 := norm_sub_le
          (φ x * (Complex.I * k * greenFun k y x) -
            (φ x - φ y) * (Complex.exp (Complex.I * k * r) / (4 * Real.pi * r ^ 2)) -
            φ y * ((Complex.exp (Complex.I * k * r) - 1) / (4 * Real.pi * r ^ 2)))
          (greenFun k y x * fderiv ℝ φ x ((r⁻¹ : ℝ) • (x - y)))
        have htri2 := norm_sub_le
          (φ x * (Complex.I * k * greenFun k y x) -
            (φ x - φ y) * (Complex.exp (Complex.I * k * r) / (4 * Real.pi * r ^ 2)))
          (φ y * ((Complex.exp (Complex.I * k * r) - 1) / (4 * Real.pi * r ^ 2)))
        have htri3 := norm_sub_le
          (φ x * (Complex.I * k * greenFun k y x))
          ((φ x - φ y) * (Complex.exp (Complex.I * k * r) / (4 * Real.pi * r ^ 2)))
        have htot : (|k| * ‖φ y‖) / (4 * Real.pi * ε) + (|k| * M' * R₀) / (4 * Real.pi * ε) +
            M' / (4 * Real.pi * ε) + (|k| * ‖φ y‖) / (4 * Real.pi * ε) +
            M' / (4 * Real.pi * ε) =
            (2 * |k| * ‖φ y‖ + |k| * M' * R₀ + 2 * M') / (4 * Real.pi * ε) := by ring
        calc ‖φ x * (Complex.I * k * greenFun k y x) -
              (φ x - φ y) * (Complex.exp (Complex.I * k * r) / (4 * Real.pi * r ^ 2)) -
              φ y * ((Complex.exp (Complex.I * k * r) - 1) / (4 * Real.pi * r ^ 2)) -
              greenFun k y x * fderiv ℝ φ x ((r⁻¹ : ℝ) • (x - y))‖
            ≤ ‖φ x * (Complex.I * k * greenFun k y x)‖ +
              ‖(φ x - φ y) * (Complex.exp (Complex.I * k * r) / (4 * Real.pi * r ^ 2))‖ +
              ‖φ y * ((Complex.exp (Complex.I * k * r) - 1) / (4 * Real.pi * r ^ 2))‖ +
              ‖greenFun k y x * fderiv ℝ φ x ((r⁻¹ : ℝ) • (x - y))‖ := by linarith
          _ ≤ ((|k| * ‖φ y‖) / (4 * Real.pi * ε) + (|k| * M' * R₀) / (4 * Real.pi * ε)) +
              M' / (4 * Real.pi * ε) + (|k| * ‖φ y‖) / (4 * Real.pi * ε) +
              M' / (4 * Real.pi * ε) := by
                have ht1'' : ‖φ x * (Complex.I * k * greenFun k y x)‖ ≤
                    (|k| * ‖φ y‖) / (4 * Real.pi * ε) + (|k| * M' * R₀) / (4 * Real.pi * ε) :=
                  ht1'.trans (add_le_add le_rfl hsub1)
                linarith
          _ = (2 * |k| * ‖φ y‖ + |k| * M' * R₀ + 2 * M') / (4 * Real.pi * ε) := by linarith
      calc |deriv Real.smoothTransition (r / ε - 1)| / ε *
            ‖φ x * (Complex.I * k * greenFun k y x) -
              (φ x - φ y) * (Complex.exp (Complex.I * k * r) / (4 * Real.pi * r ^ 2)) -
              φ y * ((Complex.exp (Complex.I * k * r) - 1) / (4 * Real.pi * r ^ 2)) -
              greenFun k y x * fderiv ℝ φ x ((r⁻¹ : ℝ) • (x - y))‖
          ≤ (B / ε) * ((2 * |k| * ‖φ y‖ + |k| * M' * R₀ + 2 * M') / (4 * Real.pi * ε)) := by
            gcongr
            exact hB _
        _ = C_rem / ε ^ 2 := by simp only [C_rem]; ring
  have hnorm_int : ‖∫ x : E3, (fullFun x - mainFun x) ∂volume‖ ≤
      C_rem * (32 / 3 * Real.pi) * ε := by
    have h1 : ∫ x : E3, (fullFun x - mainFun x) ∂volume =
        ∫ x in Metric.ball y (2 * ε), (fullFun x - mainFun x) ∂volume := by
      rw [← setIntegral_univ, ← integral_indicator MeasurableSet.univ,
        ← integral_indicator Metric.isOpen_ball.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ Metric.ball y (2 * ε)
      · simp [hx]
      · simp [hx, hrem_zero x hx]
    rw [h1]
    have hbd_int := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (μ := volume) (s := Metric.ball y (2 * ε)) (C := C_rem / ε ^ 2)
      measure_ball_lt_top (fun x hx => hrem_bd x hx)
    refine hbd_int.trans ?_
    rw [volume_ball_fin_three_real y (by positivity)]
    have hrew : (C_rem / ε ^ 2) * (4 / 3 * Real.pi * (2 * ε) ^ 3) =
        C_rem * (32 / 3 * Real.pi) * ε := by field_simp [hε.ne']; ring
    exact le_of_eq hrew
  have hn' : C_rem * (32 / 3 * Real.pi) * ε < δ := by
    simp only [Real.dist_eq, sub_zero,
      abs_of_nonneg (by positivity : 0 ≤ C_rem * (32 / 3 * Real.pi) * ε)] at hn
    exact hn
  exact lt_of_le_of_lt hnorm_int hn'

private lemma contDiff_etaInner_mul {f : E3 → ℂ} {p : E3} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContDiffOn ℝ ∞ f {p}ᶜ) :
    ContDiff ℝ ∞ (fun x => etaInner p δ x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hlt : ‖x - p‖ < δ
  · have hopen : IsOpen {z : E3 | ‖z - p‖ < δ} :=
      isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
    have heq : (fun z => etaInner p δ z * f z) =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
      Filter.Eventually.mono (hopen.mem_nhds hlt) fun z hz => by
        simp [etaInner_eq_zero_of_le hδ hz.le]
    have h0 : ContDiffAt ℝ ∞ (fun _ : E3 => (0 : ℂ)) x := contDiffAt_const
    exact h0.congr_of_eventuallyEq heq
  · push Not at hlt
    have hxp : x ≠ p := fun h => by subst h; simp at hlt; linarith
    exact ((contDiff_etaInner p hδ).contDiffAt).mul (hf.contDiffAt (isOpen_ne.mem_nhds hxp))

private lemma distributional_helmholtz_greenFun (k : ℝ) (y : E3)
    (φ : E3 → ℂ) (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    ∫ x : E3, greenFun k y x * (Δ φ x + (k : ℂ) ^ 2 * φ x) ∂volume = -φ y := by
  let ε : ℕ → ℝ := fun n => 1 / (4 * ((n : ℝ) + 1))
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by positivity
  -- Step 1: DCT shows `∫ (etaInner y (ε n) * G) * (Δ φ + k² φ) → ∫ G * (Δ φ + k² φ)`
  have hLφ_cont : Continuous (fun x : E3 => Δ φ x + (k : ℂ) ^ 2 * φ x) :=
    (continuous_laplacian (hφ.of_le (by norm_num))).add (continuous_const.mul hφ.continuous)
  have hLφ_supp : HasCompactSupport (fun x : E3 => Δ φ x + (k : ℂ) ^ 2 * φ x) := by
    refine hsupp.mono' fun x hx => ?_
    by_contra hnot
    have h0 : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hlap0 : Δ φ x = 0 := laplacian_eq_zero_of_eventuallyEq_const h0
    have hφ0 : φ x = 0 := h0.self_of_nhds
    exact hx (by simp [hlap0, hφ0])
  have hGLφ_int :
      Integrable (fun x : E3 => greenFun k y x * (Δ φ x + (k : ℂ) ^ 2 * φ x)) volume := by
    obtain ⟨R, hR⟩ := hLφ_supp.isCompact.isBounded.subset_closedBall y
    have hG_int : IntegrableOn (greenFun k y) (Metric.closedBall y (max R 1)) volume :=
      (locallyIntegrable_greenFun k y).integrableOn_isCompact (isCompact_closedBall y (max R 1))
    obtain ⟨M, hM⟩ := hLφ_supp.isCompact.exists_bound_of_continuousOn hLφ_cont.continuousOn
    have hbd : Integrable (fun x : E3 => (Metric.closedBall y (max R 1)).indicator
        (fun z => greenFun k y z * (Δ φ z + (k : ℂ) ^ 2 * φ z)) x) volume := by
      rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
      refine Integrable.mono' (hG_int.norm.const_mul (max M 0)) ?_ ?_
      · exact (hG_int.aestronglyMeasurable.mul hLφ_cont.aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with x hx
        rw [norm_mul]
        by_cases hmem : x ∈ tsupport (fun z : E3 => Δ φ z + (k : ℂ) ^ 2 * φ z)
        · calc ‖greenFun k y x‖ * ‖Δ φ x + (k : ℂ) ^ 2 * φ x‖
              ≤ ‖greenFun k y x‖ * max M 0 := by gcongr; exact (hM x hmem).trans (le_max_left _ _)
            _ = max M 0 * ‖greenFun k y x‖ := mul_comm _ _
        · have h0 : Δ φ x + (k : ℂ) ^ 2 * φ x = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun z : E3 => Δ φ z + (k : ℂ) ^ 2 * φ z) hmem
          simp only [h0, norm_zero, mul_zero]; positivity
    refine hbd.congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Metric.closedBall y (max R 1)
    · simp [hx]
    · simp only [Set.indicator_of_notMem hx]
      have hnot : x ∉ tsupport (fun z : E3 => Δ φ z + (k : ℂ) ^ 2 * φ z) := fun hmem =>
        hx (Metric.closedBall_subset_closedBall (le_max_left R 1) (hR hmem))
      have h0 := image_eq_zero_of_notMem_tsupport
        (f := fun z : E3 => Δ φ z + (k : ℂ) ^ 2 * φ z) hnot
      simp [h0]
  have hdct : Tendsto
      (fun n : ℕ => ∫ x : E3,
        (etaInner y (ε n) x * greenFun k y x) * (Δ φ x + (k : ℂ) ^ 2 * φ x) ∂volume)
      atTop (𝓝 (∫ x : E3, greenFun k y x * (Δ φ x + (k : ℂ) ^ 2 * φ x) ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun x => ‖greenFun k y x * (Δ φ x + (k : ℂ) ^ 2 * φ x)‖) ?_ hGLφ_int.norm ?_ ?_
    · intro n
      have hcont : Continuous (fun x =>
          (etaInner y (ε n) x * greenFun k y x) * (Δ φ x + (k : ℂ) ^ 2 * φ x)) :=
        (contDiff_etaInner_mul (hε_pos n) (contDiffOn_greenFun k y)).continuous.mul hLφ_cont
      exact hcont.aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun x => ?_
      rw [mul_assoc, norm_mul]
      calc ‖etaInner y (ε n) x‖ * ‖greenFun k y x * (Δ φ x + (k : ℂ) ^ 2 * φ x)‖
          ≤ 1 * ‖greenFun k y x * (Δ φ x + (k : ℂ) ^ 2 * φ x)‖ := by
            gcongr; exact norm_etaInner_le y (ε n) x
        _ = ‖greenFun k y x * (Δ φ x + (k : ℂ) ^ 2 * φ x)‖ := one_mul _
    · have hae : ∀ᵐ x : E3 ∂volume, x ≠ y := by
        rw [ae_iff]; simp
      filter_upwards [hae] with x hxy
      have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hev : ∀ᶠ n : ℕ in atTop, 2 * ε n ≤ ‖x - y‖ := by
        have hlim : Tendsto (fun n : ℕ => 2 * ε n) atTop (𝓝 0) := by
          have hden : Tendsto (fun n : ℕ => 4 * ((n : ℝ) + 1)) atTop atTop :=
            (tendsto_atTop_add_const_right atTop (1 : ℝ)
              (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (by norm_num)
          have h2 : Tendsto (fun n : ℕ => 2 * (1 / (4 * ((n : ℝ) + 1)))) atTop (𝓝 0) := by
            have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden).const_mul 2
            simpa [mul_zero] using h1
          exact h2
        exact (hlim.eventually (gt_mem_nhds hr)).mono fun n hn => hn.le
      refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
      simp [etaInner_eq_one_of_le (hε_pos n) hn]
  -- Step 2: Rewrite each integral via `integral_mul_laplacian_symm` + `integral_shell_ibp`
  have hrew : ∀ n : ℕ,
      ∫ x : E3, (etaInner y (ε n) x * greenFun k y x) * (Δ φ x + (k : ℂ) ^ 2 * φ x) ∂volume =
      ∫ x : E3, ∑ i : Fin 3,
        (φ x * fderiv ℝ (greenFun k y) x (eb i) - greenFun k y x * fderiv ℝ φ x (eb i)) *
          fderiv ℝ (etaInner y (ε n)) x (eb i) ∂volume := by
    intro n
    let ηG : E3 → ℂ := fun x => etaInner y (ε n) x * greenFun k y x
    have hηG_cd : ContDiff ℝ 2 ηG :=
      (contDiff_etaInner_mul (hε_pos n) (contDiffOn_greenFun k y)).of_le (by norm_num)
    have h1 : ∫ x : E3, ηG x * (Δ φ x + (k : ℂ) ^ 2 * φ x) ∂volume =
        ∫ x : E3, (Δ ηG x + (k : ℂ) ^ 2 * ηG x) * φ x ∂volume := by
      have hint1 : Integrable (fun x => ηG x * Δ φ x) volume := by
        have hlap_cont : Continuous (Δ φ) := continuous_laplacian (hφ.of_le (by norm_num))
        have hlap_supp : HasCompactSupport (Δ φ) := by
          refine hsupp.mono' fun x hx => ?_
          by_contra hnot
          have h0 : φ =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          exact hx (laplacian_eq_zero_of_eventuallyEq_const h0)
        exact (hηG_cd.continuous.mul hlap_cont).integrable_of_hasCompactSupport hlap_supp.mul_left
      have hint2 : Integrable (fun x => ηG x * ((k : ℂ) ^ 2 * φ x)) volume :=
        (hηG_cd.continuous.mul (continuous_const.mul hφ.continuous)).integrable_of_hasCompactSupport
          (hsupp.mul_left.mul_left)
      have hint3 : Integrable (fun x => Δ ηG x * φ x) volume :=
        ((continuous_laplacian hηG_cd).mul hφ.continuous).integrable_of_hasCompactSupport
          hsupp.mul_left
      have hint4 : Integrable (fun x => (k : ℂ) ^ 2 * ηG x * φ x) volume :=
        ((continuous_const.mul hηG_cd.continuous).mul
          hφ.continuous).integrable_of_hasCompactSupport hsupp.mul_left
      simp_rw [mul_add, add_mul]
      rw [integral_add hint1 hint2, integral_add hint3 hint4,
        integral_mul_laplacian_symm hηG_cd (hφ.of_le (by norm_num)) hsupp]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [h1]
    -- Use smooth extension `Gext` of `greenFun k y` agreeing on `‖x - y‖ ≥ ε n / 2`
    let Gext : E3 → ℂ := fun x => etaInner y (ε n / 4) x * greenFun k y x
    have hGext_cd : ContDiff ℝ 1 Gext :=
      (contDiff_etaInner_mul (by positivity : 0 < ε n / 4)
        (contDiffOn_greenFun k y)).of_le (by norm_num)
    have hpt_eq : ∀ x : E3,
        (Δ ηG x + (k : ℂ) ^ 2 * ηG x) * φ x =
          φ x * (Δ (etaInner y (ε n)) x * Gext x +
            2 * ∑ i : Fin 3, fderiv ℝ (etaInner y (ε n)) x (eb i) * fderiv ℝ Gext x (eb i)) := by
      intro x
      by_cases hlt : ‖x - y‖ < ε n
      · have hopen : IsOpen {z : E3 | ‖z - y‖ < ε n} :=
          isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
        have hη0 : etaInner y (ε n) =ᶠ[𝓝 x] 0 :=
          Filter.Eventually.mono (hopen.mem_nhds hlt) fun z hz =>
            etaInner_eq_zero_of_le (hε_pos n) hz.le
        have hηG0 : ηG =ᶠ[𝓝 x] 0 := hη0.mono fun z hz => by simp [ηG, hz]
        have hdη : fderiv ℝ (etaInner y (ε n)) x = 0 := by rw [hη0.fderiv_eq]; simp
        have hlap_η : Δ (etaInner y (ε n)) x = 0 := laplacian_eq_zero_of_eventuallyEq_const hη0
        have hlap_ηG : Δ ηG x = 0 := laplacian_eq_zero_of_eventuallyEq_const hηG0
        simp [hlap_ηG, hηG0.self_of_nhds, hlap_η, hdη]
      · push Not at hlt
        have hxy : x ≠ y := fun h => by subst h; simp at hlt; linarith [hε_pos n]
        have hopen : IsOpen {z : E3 | ε n / 2 < ‖z - y‖} :=
          isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
        have hgt : ε n / 2 < ‖x - y‖ := by linarith [hε_pos n]
        have hGeq : Gext =ᶠ[𝓝 x] greenFun k y :=
          Filter.Eventually.mono (hopen.mem_nhds hgt) fun z hz => by
            have h2 : 2 * (ε n / 4) ≤ ‖z - y‖ := by linarith
            simp [Gext, etaInner_eq_one_of_le (by positivity : 0 < ε n / 4) h2]
        have hlm := laplacian_mul_at
          ((contDiff_etaInner y (hε_pos n)).contDiffAt.of_le (by norm_num))
          (((contDiffOn_greenFun k y).contDiffAt (isOpen_ne.mem_nhds hxy)).of_le (by norm_num))
        have hhelm := helmholtz_greenFun k hxy
        rw [show Δ ηG x = Δ (fun z => etaInner y (ε n) z * greenFun k y z) x from rfl, hlm,
          hGeq.self_of_nhds, hGeq.fderiv_eq]
        simp only [ηG]
        linear_combination φ x * etaInner y (ε n) x * hhelm
    simp_rw [hpt_eq]
    rw [integral_shell_ibp (hφ.of_le (by norm_num)) hGext_cd
      ((contDiff_etaInner y (hε_pos n)).of_le (by norm_num))
      (hasCompactSupport_fderiv_etaInner y (hε_pos n))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hlt : ‖x - y‖ < ε n
    · simp [fderiv_etaInner_eq_zero_of_lt (hε_pos n) hlt]
    · push Not at hlt
      have hopen : IsOpen {z : E3 | ε n / 2 < ‖z - y‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
      have hGeq : Gext =ᶠ[𝓝 x] greenFun k y :=
        Filter.Eventually.mono (hopen.mem_nhds (by change ε n / 2 < ‖x - y‖; linarith [hε_pos n]))
          fun z (hz : ε n / 2 < ‖z - y‖) => by
            have h2 : 2 * (ε n / 4) ≤ ‖z - y‖ := by linarith
            dsimp only [Gext]
            rw [etaInner_eq_one_of_le (by positivity : 0 < ε n / 4) h2, one_mul]
      simp [hGeq.self_of_nhds, hGeq.fderiv_eq]
  have hlim2 := inner_shell_limit k y (R₀ := 1) zero_lt_one (hφ.of_le (by norm_num)).contDiffOn
  simp_rw [hrew] at hdct
  exact tendsto_nhds_unique hdct hlim2

/-! ### Section 4: Uniqueness under the Sommerfeld radiation condition -/

private noncomputable def chiOuter (R : ℝ) (x : E3) : ℂ :=
  (Real.smoothTransition (2 - ‖x‖ / R) : ℂ)

private noncomputable def wOuter (R : ℝ) (x : E3) : ℝ :=
  deriv Real.smoothTransition (2 - ‖x‖ / R) / R

private lemma contDiff_chiOuter {R : ℝ} (hR : 0 < R) : ContDiff ℝ ∞ (chiOuter R) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hlt : ‖x‖ < R
  · have hopen : IsOpen {z : E3 | ‖z‖ < R} := isOpen_lt continuous_norm continuous_const
    have heq : chiOuter R =ᶠ[𝓝 x] 1 :=
      Filter.Eventually.mono (hopen.mem_nhds hlt) fun z hz => by
        have hge : 1 ≤ 2 - ‖z‖ / R := by
          have : ‖z‖ / R ≤ 1 := by rw [div_le_iff₀ hR, one_mul]; exact hz.le
          linarith
        simp [chiOuter, Real.smoothTransition.one_of_one_le hge]
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · push Not at hlt
    have hx0 : x ≠ 0 := fun h => by subst h; simp at hlt; linarith
    have hnorm : ContDiffAt ℝ ∞ (fun z : E3 => ‖z‖) x := contDiffAt_norm ℝ hx0
    have harg : ContDiffAt ℝ ∞ (fun z : E3 => 2 - ‖z‖ / R) x :=
      contDiffAt_const.sub (hnorm.div_const R)
    have hst : ContDiffAt ℝ ∞ (fun z : E3 => Real.smoothTransition (2 - ‖z‖ / R)) x :=
      (Real.smoothTransition.contDiffAt (n := (⊤ : ℕ∞))).comp x harg
    exact (Complex.ofRealCLM.contDiff (n := ∞)).contDiffAt.comp x hst

private lemma chiOuter_eq_one_of_le {R : ℝ} (hR : 0 < R) {x : E3} (hx : ‖x‖ ≤ R) :
    chiOuter R x = 1 := by
  have hge : 1 ≤ 2 - ‖x‖ / R := by
    have : ‖x‖ / R ≤ 1 := by rw [div_le_iff₀ hR, one_mul]; exact hx
    linarith
  simp [chiOuter, Real.smoothTransition.one_of_one_le hge]

private lemma chiOuter_eq_zero_of_le {R : ℝ} (hR : 0 < R) {x : E3} (hx : 2 * R ≤ ‖x‖) :
    chiOuter R x = 0 := by
  have hle : 2 - ‖x‖ / R ≤ 0 := by
    have : 2 ≤ ‖x‖ / R := by rw [le_div_iff₀ hR]; exact hx
    linarith
  simp [chiOuter, Real.smoothTransition.zero_of_nonpos hle]

private lemma hasCompactSupport_chiOuter {R : ℝ} (hR : 0 < R) : HasCompactSupport (chiOuter R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R)) ?_
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hx (chiOuter_eq_zero_of_le hR hgt.le)

private lemma fderiv_chiOuter_eq_zero_of_lt {R : ℝ} (hR : 0 < R) {x : E3} (hx : ‖x‖ < R) :
    fderiv ℝ (chiOuter R) x = 0 := by
  have hopen : IsOpen {z : E3 | ‖z‖ < R} := isOpen_lt continuous_norm continuous_const
  have heq : chiOuter R =ᶠ[𝓝 x] 1 :=
    Filter.Eventually.mono (hopen.mem_nhds hx) fun z hz => chiOuter_eq_one_of_le hR hz.le
  rw [heq.fderiv_eq]; simp

private lemma fderiv_chiOuter_eq_zero_of_gt {R : ℝ} (hR : 0 < R) {x : E3} (hx : 2 * R < ‖x‖) :
    fderiv ℝ (chiOuter R) x = 0 := by
  have hopen : IsOpen {z : E3 | 2 * R < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have heq : chiOuter R =ᶠ[𝓝 x] 0 :=
    Filter.Eventually.mono (hopen.mem_nhds hx) fun z hz => chiOuter_eq_zero_of_le hR hz.le
  rw [heq.fderiv_eq]; simp

private lemma hasCompactSupport_fderiv_chiOuter {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (fderiv ℝ (chiOuter R)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R)) ?_
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hx (fderiv_chiOuter_eq_zero_of_gt hR hgt)

private lemma fderiv_chiOuter_apply {R : ℝ} (_hR : 0 < R) {x : E3} (hx : x ≠ 0) (v : E3) :
    fderiv ℝ (chiOuter R) x v = -((wOuter R x * (⟪x, v⟫ / ‖x‖) : ℝ) : ℂ) := by
  have hst : HasDerivAt (fun r : ℝ => (Real.smoothTransition (2 - r / R) : ℂ))
      ((-wOuter R x : ℝ) : ℂ) ‖x‖ := by
    have harg : HasDerivAt (fun r : ℝ => 2 - r / R) (-(1 / R)) ‖x‖ := by
      simpa using ((hasDerivAt_id ‖x‖).div_const R).const_sub 2
    have hd_st : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 - ‖x‖ / R))
        (2 - ‖x‖ / R) :=
      ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
        (2 - ‖x‖ / R)).hasDerivAt
    have hcomp := hd_st.comp ‖x‖ harg
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ‖x‖ hcomp
    exact h1.congr_deriv (by simp [wOuter, div_eq_mul_inv])
  have hcomp : HasFDerivAt (chiOuter R) _ x :=
    hst.hasFDerivAt.comp x (hasFDerivAt_norm_ne hx)
  rw [hcomp.fderiv]
  simp [div_eq_inv_mul, Complex.real_smul]
  ring

private lemma wOuter_nonneg {R : ℝ} (hR : 0 < R) (x : E3) : 0 ≤ wOuter R x :=
  div_nonneg (deriv_smoothTransition_nonneg _) hR.le

private lemma wOuter_eq_zero_of_lt {R : ℝ} (hR : 0 < R) {x : E3} (hx : ‖x‖ < R) :
    wOuter R x = 0 := by
  have hgt : 1 < 2 - ‖x‖ / R := by
    have : ‖x‖ / R < 1 := by rw [div_lt_iff₀ hR, one_mul]; exact hx
    linarith
  simp [wOuter, deriv_smoothTransition_eq_zero_of_gt hgt]

private lemma wOuter_eq_zero_of_gt {R : ℝ} (hR : 0 < R) {x : E3} (hx : 2 * R < ‖x‖) :
    wOuter R x = 0 := by
  have hlt : 2 - ‖x‖ / R < 0 := by
    have : 2 < ‖x‖ / R := by rw [lt_div_iff₀ hR]; exact hx
    linarith
  simp [wOuter, deriv_smoothTransition_eq_zero_of_lt hlt]

private lemma helmholtz_diff_away (k : ℝ) (y : E3) {H : E3 → ℂ}
    (hH_cd : ContDiffOn ℝ ∞ H {y}ᶜ)
    (hH_dist : ∀ φ : E3 → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, H x * (Δ φ x + (k : ℂ) ^ 2 * φ x) ∂volume = -φ y) :
    ∀ x : E3, x ≠ y → Δ (fun z => H z - greenFun k y z) x +
      (k : ℂ) ^ 2 * (H x - greenFun k y x) = 0 := by
  let u : E3 → ℂ := fun z => H z - greenFun k y z
  have hu_cd : ContDiffOn ℝ ∞ u {y}ᶜ := hH_cd.sub (contDiffOn_greenFun k y)
  intro x₀ hx₀
  by_contra hne
  -- Let `L u z = Δ u z + k² u z`, continuous near `x₀`
  let Lu : E3 → ℂ := fun z => Δ u z + (k : ℂ) ^ 2 * u z
  have hLu_cont : ContinuousAt Lu x₀ := by
    have hu_at : ContDiffAt ℝ 2 u x₀ :=
      (hu_cd.contDiffAt (isOpen_ne.mem_nhds hx₀)).of_le (by norm_num)
    exact (continuousAt_laplacian hu_at).add (continuousAt_const.mul hu_at.continuousAt)
  let c : ℂ := starRingEnd ℂ (Lu x₀)
  have hpos0 : 0 < (c * Lu x₀).re := by
    have h := Complex.mul_conj (Lu x₀)
    have h1 : c * Lu x₀ = Complex.normSq (Lu x₀) := by rw [mul_comm, h]
    rw [h1, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hne
  have hre_cont : ContinuousAt (fun z => (c * Lu z).re) x₀ :=
    Complex.continuous_re.continuousAt.comp (continuousAt_const.mul hLu_cont)
  have hev_pos : ∀ᶠ z in 𝓝 x₀, 0 < (c * Lu z).re ∧ z ≠ y :=
    (hre_cont.eventually (lt_mem_nhds hpos0)).and (isOpen_ne.mem_nhds hx₀)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hev_pos
  -- Smooth bump `b` centered at `x₀` with `rIn = r / 4`, `rOut = r / 2`
  let b : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let φ : E3 → ℂ := fun z => (b z : ℂ)
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (Complex.ofRealCLM.contDiff (n := ∞)).comp b.contDiff
  have hφ_supp : HasCompactSupport φ := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hy_not_in : y ∉ Metric.closedBall x₀ (r / 2) := by
    intro hmem
    have hdist : dist y x₀ < r := by
      simp only [Metric.mem_closedBall] at hmem; linarith
    exact (hr_sub hdist).2 rfl
  have hφy : φ y = 0 := by
    have : b y = 0 := b.zero_of_le_dist (by
      simp only [Metric.mem_closedBall, not_le] at hy_not_in; exact hy_not_in.le)
    simp [φ, this]
  -- Both `H * (Δ φ + k² φ)` and `G * (Δ φ + k² φ)` are integrable (supported away from `y`)
  have hsupp_sub : tsupport (fun z : E3 => Δ φ z + (k : ℂ) ^ 2 * φ z) ⊆
      Metric.closedBall x₀ (r / 2) := by
    have hsub1 : tsupport (fun z : E3 => Δ φ z + (k : ℂ) ^ 2 * φ z) ⊆ tsupport φ := by
      refine closure_minimal (fun z hz => ?_) isClosed_closure
      by_contra hnot
      have h0 : φ =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      have hlap0 : Δ φ z = 0 := laplacian_eq_zero_of_eventuallyEq_const h0
      exact hz (by simp [hlap0, h0.self_of_nhds])
    have hsub2 : tsupport φ ⊆ tsupport b := by
      refine closure_minimal (fun z hz => subset_closure ?_) isClosed_closure
      simpa [φ] using hz
    exact hsub1.trans (hsub2.trans (by rw [b.tsupport_eq]))
  have hdist_u : ∫ z : E3, u z * (Δ φ z + (k : ℂ) ^ 2 * φ z) ∂volume = 0 := by
    have hH_eq := hH_dist φ hφ_cd hφ_supp
    have hG_eq := distributional_helmholtz_greenFun k y φ hφ_cd hφ_supp
    have hLφ_cont : Continuous (fun z : E3 => Δ φ z + (k : ℂ) ^ 2 * φ z) :=
      (continuous_laplacian (hφ_cd.of_le (by norm_num))).add (continuous_const.mul hφ_cd.continuous)
    have hLφ_supp : HasCompactSupport (fun z : E3 => Δ φ z + (k : ℂ) ^ 2 * φ z) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (r / 2))
        (subset_closure.trans hsupp_sub)
    have hint_of_cd : ∀ f : E3 → ℂ, ContDiffOn ℝ ∞ f {y}ᶜ →
        Integrable (fun z => f z * (Δ φ z + (k : ℂ) ^ 2 * φ z)) volume := by
      intro f hf
      have hcont : Continuous (fun z => f z * (Δ φ z + (k : ℂ) ^ 2 * φ z)) := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hzy : z = y
        · subst hzy
          have hopen : IsOpen (Metric.closedBall x₀ (r / 2))ᶜ :=
            Metric.isClosed_closedBall.isOpen_compl
          have heq : (fun w => f w * (Δ φ w + (k : ℂ) ^ 2 * φ w)) =ᶠ[𝓝 z] 0 :=
            Filter.Eventually.mono (hopen.mem_nhds hy_not_in) fun w hw => by
              have hnot : w ∉ tsupport (fun z : E3 => Δ φ z + (k : ℂ) ^ 2 * φ z) :=
                fun hm => hw (hsupp_sub hm)
              have h0 := image_eq_zero_of_notMem_tsupport
                (f := fun z : E3 => Δ φ z + (k : ℂ) ^ 2 * φ z) hnot
              simp [h0]
          exact continuousAt_const.congr heq.symm
        · exact (hf.contDiffAt (isOpen_ne.mem_nhds hzy)).continuousAt.mul hLφ_cont.continuousAt
      exact hcont.integrable_of_hasCompactSupport hLφ_supp.mul_left
    have heq_sub : (fun z => u z * (Δ φ z + (k : ℂ) ^ 2 * φ z)) =
        fun z => H z * (Δ φ z + (k : ℂ) ^ 2 * φ z) -
          greenFun k y z * (Δ φ z + (k : ℂ) ^ 2 * φ z) := by
      funext z; simp [u, sub_mul]
    rw [heq_sub,
      integral_sub (hint_of_cd H hH_cd) (hint_of_cd (greenFun k y) (contDiffOn_greenFun k y)),
      hH_eq, hG_eq, hφy]
    simp
  -- Integrate by parts using smooth extension `uext` agreeing with `u` on `closedBall x₀ (r / 2)`
  have hδ : 0 < dist y x₀ - r / 2 := by
    simp only [Metric.mem_closedBall, not_le] at hy_not_in; linarith
  let δ := (dist y x₀ - r / 2) / 4
  have hδ_pos : 0 < δ := by positivity
  let uext : E3 → ℂ := fun z => etaInner y δ z * u z
  have huext_cd : ContDiff ℝ 2 uext := (contDiff_etaInner_mul hδ_pos hu_cd).of_le (by norm_num)
  have huext_eq : ∀ z ∈ Metric.ball x₀ (r / 2 + δ), uext =ᶠ[𝓝 z] u := by
    intro z hz
    have hopen : IsOpen {w : E3 | 2 * δ < ‖w - y‖} :=
      isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
    have hgt : 2 * δ < ‖z - y‖ := by
      simp only [Metric.mem_ball, dist_eq_norm] at hz
      have htri : dist y x₀ ≤ ‖z - y‖ + ‖z - x₀‖ := by
        rw [dist_comm, dist_eq_norm]
        calc ‖x₀ - y‖ = ‖(z - y) - (z - x₀)‖ := by abel_nf
          _ ≤ ‖z - y‖ + ‖z - x₀‖ := norm_sub_le _ _
      simp only [δ] at hz ⊢
      linarith
    exact Filter.Eventually.mono (hopen.mem_nhds hgt) fun w hw => by
      simp [uext, etaInner_eq_one_of_le hδ_pos hw.le]
  have hibp : ∫ z : E3, Lu z * φ z ∂volume = 0 := by
    have h1 : ∫ z : E3, uext z * (Δ φ z + (k : ℂ) ^ 2 * φ z) ∂volume =
        ∫ z : E3, (Δ uext z + (k : ℂ) ^ 2 * uext z) * φ z ∂volume := by
      have hlap_cont : Continuous (Δ φ) := continuous_laplacian (hφ_cd.of_le (by norm_num))
      have hlap_supp : HasCompactSupport (Δ φ) := by
        refine hφ_supp.mono' fun x hx => ?_
        by_contra hnot
        have h0 : φ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        exact hx (laplacian_eq_zero_of_eventuallyEq_const h0)
      have hlap_u_cont : Continuous (Δ uext) := continuous_laplacian huext_cd
      have hint_a : Integrable (fun z : E3 => uext z * Δ φ z) volume :=
        (huext_cd.continuous.mul hlap_cont).integrable_of_hasCompactSupport hlap_supp.mul_left
      have hint_b : Integrable (fun z : E3 => uext z * ((k : ℂ) ^ 2 * φ z)) volume :=
        (huext_cd.continuous.mul
          (continuous_const.mul hφ_cd.continuous)).integrable_of_hasCompactSupport
          hφ_supp.mul_left.mul_left
      have hint_c : Integrable (fun z : E3 => Δ uext z * φ z) volume :=
        (hlap_u_cont.mul hφ_cd.continuous).integrable_of_hasCompactSupport hφ_supp.mul_left
      have hint_d : Integrable (fun z : E3 => (k : ℂ) ^ 2 * uext z * φ z) volume :=
        ((continuous_const.mul huext_cd.continuous).mul
          hφ_cd.continuous).integrable_of_hasCompactSupport
          hφ_supp.mul_left
      simp_rw [mul_add, add_mul]
      rw [integral_add hint_a hint_b, integral_add hint_c hint_d,
        integral_mul_laplacian_symm huext_cd (hφ_cd.of_le (by norm_num)) hφ_supp]
      congr 1; refine integral_congr_ae (ae_of_all _ fun z => by ring)
    have hlhs : ∫ z : E3, uext z * (Δ φ z + (k : ℂ) ^ 2 * φ z) ∂volume =
        ∫ z : E3, u z * (Δ φ z + (k : ℂ) ^ 2 * φ z) ∂volume := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hm : z ∈ Metric.closedBall x₀ (r / 2)
      · have hz_ball : z ∈ Metric.ball x₀ (r / 2 + δ) := by
          simp only [Metric.mem_closedBall, Metric.mem_ball] at hm ⊢; linarith
        have hzeq : uext z = u z := (huext_eq z hz_ball).self_of_nhds
        dsimp only
        rw [hzeq]
      · have hnot : z ∉ tsupport (fun w : E3 => Δ φ w + (k : ℂ) ^ 2 * φ w) :=
          fun h => hm (hsupp_sub h)
        have h0 := image_eq_zero_of_notMem_tsupport
          (f := fun w : E3 => Δ φ w + (k : ℂ) ^ 2 * φ w) hnot
        simp [h0]
    have hrhs : ∫ z : E3, (Δ uext z + (k : ℂ) ^ 2 * uext z) * φ z ∂volume =
        ∫ z : E3, Lu z * φ z ∂volume := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hm : z ∈ Metric.closedBall x₀ (r / 2)
      · have hz_ball : z ∈ Metric.ball x₀ (r / 2 + δ) := by
          simp only [Metric.mem_closedBall, Metric.mem_ball] at hm ⊢; linarith
        have heq := huext_eq z hz_ball
        have hlap_eq := (InnerProductSpace.laplacian_congr_nhds heq).self_of_nhds
        simp [Lu, hlap_eq, heq.self_of_nhds]
      · have h0 : b z = 0 := b.zero_of_le_dist (by
          simp only [Metric.mem_closedBall, not_le] at hm; exact hm.le)
        simp [φ, h0]
    rw [← hrhs, ← h1, hlhs, hdist_u]
  -- Contradict `∫ Re(c * Lu z * φ z) = 0` with `Re(c * Lu z) * b z > 0` on `ball x₀ (r / 4)`
  have hre_zero : ∫ z : E3, (c * Lu z).re * b z ∂volume = 0 := by
    have h1 : ∫ z : E3, c * (Lu z * φ z) ∂volume = 0 := by
      rw [integral_const_mul, hibp, mul_zero]
    have h2 : (∫ z : E3, c * (Lu z * φ z) ∂volume).re =
        ∫ z : E3, (c * (Lu z * φ z)).re ∂volume := by
      have hint : Integrable (fun z : E3 => c * (Lu z * φ z)) volume := by
        have hcont : Continuous (fun z : E3 => c * (Lu z * φ z)) := by
          rw [continuous_iff_continuousAt]; intro z
          by_cases hm : z ∈ Metric.ball x₀ (r / 2 + δ)
          · have hzy : z ≠ y := by
              intro h; subst h; simp only [Metric.mem_ball, δ] at hm; linarith
            have hu_at := (hu_cd.contDiffAt (isOpen_ne.mem_nhds hzy)).of_le
              (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
            exact continuousAt_const.mul
              (((continuousAt_laplacian hu_at).add (continuousAt_const.mul hu_at.continuousAt)).mul
                hφ_cd.continuous.continuousAt)
          · have hopen : IsOpen (Metric.closedBall x₀ (r / 2))ᶜ :=
              Metric.isClosed_closedBall.isOpen_compl
            have hnot : z ∉ Metric.closedBall x₀ (r / 2) := fun h => hm (by
              simp only [Metric.mem_closedBall, Metric.mem_ball] at h ⊢; linarith)
            have heq : (fun w => c * (Lu w * φ w)) =ᶠ[𝓝 z] 0 :=
              Filter.Eventually.mono (hopen.mem_nhds hnot) fun w hw => by
                have h0 : b w = 0 := b.zero_of_le_dist (by
                  simp only [Metric.mem_closedBall, not_le] at hw; exact hw.le)
                simp [φ, h0]
            exact continuousAt_const.congr heq.symm
        exact hcont.integrable_of_hasCompactSupport (hφ_supp.mul_left.mul_left)
      exact (Complex.reCLM.integral_comp_comm hint).symm
    rw [h1, Complex.zero_re] at h2
    have hpt : ∀ z : E3, (c * (Lu z * φ z)).re = (c * Lu z).re * b z := fun z => by
      simp [φ, ← mul_assoc]
    simp_rw [hpt] at h2
    exact h2.symm
  -- Positivity on `ball x₀ (r / 4)` where `b z = 1`
  have hnonneg : ∀ z : E3, 0 ≤ (c * Lu z).re * b z := by
    intro z
    by_cases hm : z ∈ Metric.ball x₀ (r / 2)
    · have hdist : dist z x₀ < r := by
        simp only [Metric.mem_ball] at hm; linarith
      exact mul_nonneg (hr_sub hdist).1.le b.nonneg
    · have h0 : b z = 0 := b.zero_of_le_dist (by
        simp only [Metric.mem_ball, not_lt] at hm; exact hm)
      simp [h0]
  have hcont_re : Continuous (fun z : E3 => (c * Lu z).re * b z) := by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hm : z ∈ Metric.ball x₀ (r / 2 + δ)
    · have hzy : z ≠ y := fun h => by subst h; simp only [Metric.mem_ball, δ] at hm; linarith
      have hu_at := (hu_cd.contDiffAt (isOpen_ne.mem_nhds hzy)).of_le
        (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
      exact (Complex.continuous_re.continuousAt.comp
        (continuousAt_const.mul
          ((continuousAt_laplacian hu_at).add (continuousAt_const.mul hu_at.continuousAt)))).mul
        b.continuous.continuousAt
    · have hopen : IsOpen (Metric.closedBall x₀ (r / 2))ᶜ :=
        Metric.isClosed_closedBall.isOpen_compl
      have hnot : z ∉ Metric.closedBall x₀ (r / 2) := fun h => hm (by
        simp only [Metric.mem_closedBall, Metric.mem_ball] at h ⊢; linarith)
      have heq : (fun w => (c * Lu w).re * b w) =ᶠ[𝓝 z] 0 :=
        Filter.Eventually.mono (hopen.mem_nhds hnot) fun w hw => by
          have h0 : b w = 0 := b.zero_of_le_dist (by
            simp only [Metric.mem_closedBall, not_le] at hw; exact hw.le)
          simp [h0]
      exact continuousAt_const.congr heq.symm
  have hint_re : Integrable (fun z : E3 => (c * Lu z).re * b z) volume :=
    hcont_re.integrable_of_hasCompactSupport b.hasCompactSupport.mul_left
  have hae_zero := (MeasureTheory.integral_eq_zero_iff_of_nonneg hnonneg hint_re).mp hre_zero
  have hzero_x₀ : (c * Lu x₀).re * b x₀ = 0 := by
    have h1 := (Continuous.ae_eq_iff_eq volume hcont_re continuous_const).mp hae_zero
    exact congrFun h1 x₀
  have hbx₀ : b x₀ = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  rw [hbx₀, mul_one] at hzero_x₀
  linarith

private lemma weighted_L2_bound {k : ℝ} (hk : 0 < k) (y : E3) {u : E3 → ℂ}
    (hu_cd : ContDiffOn ℝ ∞ u {y}ᶜ)
    (hu_helm : ∀ x : E3, x ≠ y → Δ u x + (k : ℂ) ^ 2 * u x = 0)
    (hu_som : Tendsto (fun x : E3 =>
        (‖x‖ : ℂ) * (fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x))
      (comap (fun x : E3 => ‖x‖) atTop) (𝓝 0)) :
    ∃ M R₁ : ℝ, 0 ≤ M ∧ 2 * (‖y‖ + 1) < R₁ ∧
      ∀ R : ℝ, R₁ ≤ R → ∫ x : E3, wOuter R x * ‖u x‖ ^ 2 ∂volume ≤ M := by
  obtain ⟨B, hB0, hB⟩ := deriv_smoothTransition_bdd
  let r₀ : ℝ := ‖y‖ + 1
  have hr₀ : 0 < r₀ := by positivity
  -- Smooth extension of `u` agreeing with `u` on `‖x‖ ≥ r₀` (since `‖x - y‖ ≥ 1` there)
  let uext : E3 → ℂ := fun x => etaInner y (1 / 4) x * u x
  have huext_cd : ContDiff ℝ 2 uext :=
    (contDiff_etaInner_mul (by norm_num : (0 : ℝ) < 1 / 4) hu_cd).of_le (by norm_num)
  have huext_eq : ∀ x : E3, r₀ ≤ ‖x‖ → uext =ᶠ[𝓝 x] u := by
    intro x hx
    have hopen : IsOpen {z : E3 | (1 / 2 : ℝ) < ‖z - y‖} :=
      isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
    have hgt : (1 / 2 : ℝ) < ‖x - y‖ := by
      have : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
      linarith
    exact Filter.Eventually.mono (hopen.mem_nhds hgt) fun z (hz : (1 / 2 : ℝ) < ‖z - y‖) => by
      have h2 : 2 * (1 / 4 : ℝ) ≤ ‖z - y‖ := by linarith
      dsimp only [uext]
      rw [etaInner_eq_one_of_le (by norm_num : (0 : ℝ) < 1 / 4) h2, one_mul]
  -- Fixed inner flux `C₀` on `r₀ < ‖x‖ < 2 r₀`
  let η : E3 → ℂ := etaInner 0 r₀
  have hη_cd : ContDiff ℝ 2 η := (contDiff_etaInner 0 hr₀).of_le (by norm_num)
  let F_vec : Fin 3 → E3 → ℂ := fun i x =>
    starRingEnd ℂ (uext x) * fderiv ℝ uext x (eb i) -
      uext x * starRingEnd ℂ (fderiv ℝ uext x (eb i))
  have hF_cd : ∀ i : Fin 3, ContDiff ℝ 1 (F_vec i) := fun i => by
    have hdu : ContDiff ℝ 1 (fun x => fderiv ℝ uext x (eb i)) :=
      (huext_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hconj : ContDiff ℝ 1 (fun x => starRingEnd ℂ (uext x)) :=
      (Complex.conjCLE.contDiff (n := 1)).comp (huext_cd.of_le (by norm_num))
    have hconj_du : ContDiff ℝ 1 (fun x => starRingEnd ℂ (fderiv ℝ uext x (eb i))) :=
      (Complex.conjCLE.contDiff (n := 1)).comp hdu
    exact (hconj.mul hdu).sub ((huext_cd.of_le (by norm_num)).mul hconj_du)
  have hF_div0 : ∀ x : E3, r₀ ≤ ‖x‖ →
      ∑ i : Fin 3, fderiv ℝ (F_vec i) x (eb i) = 0 := by
    intro x hx
    have hxy : x ≠ y := fun h => by subst h; simp only [r₀] at hx; linarith
    have heq := huext_eq x hx
    have hlap_u : Δ uext x = -(k : ℂ) ^ 2 * uext x := by
      have h1 := (InnerProductSpace.laplacian_congr_nhds heq).self_of_nhds
      rw [h1, heq.self_of_nhds, neg_mul]
      exact eq_neg_of_add_eq_zero_left (hu_helm x hxy)
    have hterm : ∀ i : Fin 3, fderiv ℝ (F_vec i) x (eb i) =
        starRingEnd ℂ (uext x) * fderiv ℝ (fun z => fderiv ℝ uext z (eb i)) x (eb i) -
          uext x * starRingEnd ℂ (fderiv ℝ (fun z => fderiv ℝ uext z (eb i)) x (eb i)) := by
      intro i
      have hdu_diff : DifferentiableAt ℝ (fun z => fderiv ℝ uext z (eb i)) x :=
        ((huext_cd.fderiv_right (m := 1) (by norm_num)).clm_apply
          contDiff_const).differentiable one_ne_zero x
      have hu_diff : DifferentiableAt ℝ uext x := (huext_cd.differentiable (by norm_num)) x
      have hc1 : HasFDerivAt (fun z => starRingEnd ℂ (uext z))
          (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ uext x)) x :=
        Complex.conjCLE.hasFDerivAt.comp x hu_diff.hasFDerivAt
      have hc2 : HasFDerivAt (fun z => starRingEnd ℂ (fderiv ℝ uext z (eb i)))
          (Complex.conjCLE.toContinuousLinearMap.comp
            (fderiv ℝ (fun z => fderiv ℝ uext z (eb i)) x)) x :=
        Complex.conjCLE.hasFDerivAt.comp x hdu_diff.hasFDerivAt
      have h1 : HasFDerivAt (F_vec i) _ x :=
        (hc1.mul hdu_diff.hasFDerivAt).sub (hu_diff.hasFDerivAt.mul hc2)
      have happ := congrArg (fun L => L (eb i)) h1.fderiv
      simp only [sub_apply,
        add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply, smul_eq_mul] at happ
      rw [happ]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum,
      ← laplacian_eq_sum_second_fderiv huext_cd.contDiffAt, hlap_u]
    simp only [map_mul, map_neg, map_pow, Complex.conj_ofReal]
    ring
  -- Constant inner flux `C₀`
  let C₀ : ℝ := (∫ x : E3, (∑ i : Fin 3, fderiv ℝ η x (eb i) * F_vec i x) ∂volume).im / 2
  -- From Sommerfeld on `u`, choose `R₁ > 2 r₀` so `‖x‖ * ‖∂_r u - I k u‖ ≤ 1` for `‖x‖ ≥ R₁`
  have hsom_ev : ∀ᶠ x : E3 in comap (fun x : E3 => ‖x‖) atTop,
      ‖(‖x‖ : ℂ) * (fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x)‖ < 1 :=
    (hu_som.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).mono fun x hx => by
      simpa [Metric.mem_ball, dist_zero_right] using hx
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (eventually_comap.mp hsom_ev)
  let R₁ : ℝ := max (max R₀ (2 * r₀ + 1)) 1
  have hR₁_gt : 2 * r₀ < R₁ :=
    lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_left _ _))
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨(B * (32 / 3 * Real.pi) + 2 * k * |C₀|) / k ^ 2, R₁, by positivity, hR₁_gt,
    fun R hR => ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le hR₁_pos hR
  have hR_gt : 2 * r₀ < R := lt_of_lt_of_le hR₁_gt hR
  -- Step 1: Divergence theorem on `φ_R * F_vec` gives `∫ w_R Im(ū ∂_r u) = C₀`
  let φR : E3 → ℂ := fun x => η x * chiOuter R x
  have hφR_cd : ContDiff ℝ 1 φR :=
    (hη_cd.of_le (by norm_num)).mul ((contDiff_chiOuter hR_pos).of_le (by norm_num))
  have hφR_supp : HasCompactSupport φR := (hasCompactSupport_chiOuter hR_pos).mul_left
  have hdiv_tot : ∀ i : Fin 3,
      ∫ x : E3, fderiv ℝ (fun z => φR z * F_vec i z) x (eb i) ∂volume = 0 := fun i =>
    integral_fderiv_basis_eq_zero (hφR_cd.mul (hF_cd i)) hφR_supp.mul_right i
  have hdiv_sum : ∫ x : E3, ∑ i : Fin 3,
      (fderiv ℝ η x (eb i) * F_vec i x +
        fderiv ℝ (chiOuter R) x (eb i) * F_vec i x) ∂volume = 0 := by
    have hpt : ∀ x : E3,
        ∑ i : Fin 3, fderiv ℝ (fun z => φR z * F_vec i z) x (eb i) =
          ∑ i : Fin 3, (fderiv ℝ η x (eb i) * F_vec i x +
            fderiv ℝ (chiOuter R) x (eb i) * F_vec i x) := by
      intro x
      have hterm : ∀ i : Fin 3, fderiv ℝ (fun z => φR z * F_vec i z) x (eb i) =
          fderiv ℝ φR x (eb i) * F_vec i x + φR x * fderiv ℝ (F_vec i) x (eb i) := fun i => by
        have h1 : HasFDerivAt (fun z => φR z * F_vec i z) _ x :=
          (hφR_cd.differentiable one_ne_zero x).hasFDerivAt.mul
            ((hF_cd i).differentiable one_ne_zero x).hasFDerivAt
        have happ := congrArg (fun L => L (eb i)) h1.fderiv
        simp only [add_apply, smul_apply, smul_eq_mul] at happ
        rw [happ]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hdiv_zero_x : φR x * ∑ i : Fin 3, fderiv ℝ (F_vec i) x (eb i) = 0 := by
        by_cases hx : r₀ ≤ ‖x‖
        · rw [hF_div0 x hx, mul_zero]
        · push Not at hx
          have hη0 : η x = 0 := etaInner_eq_zero_of_le hr₀ (by simpa using hx.le)
          simp [φR, hη0]
      rw [hdiv_zero_x, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdφ : fderiv ℝ φR x (eb i) =
          fderiv ℝ η x (eb i) * chiOuter R x + η x * fderiv ℝ (chiOuter R) x (eb i) := by
        have h1 : HasFDerivAt φR _ x :=
          ((hη_cd.of_le (by norm_num)).differentiable one_ne_zero x).hasFDerivAt.mul
            (((contDiff_chiOuter hR_pos).of_le
              (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
        have happ := congrArg (fun L => L (eb i)) h1.fderiv
        simp only [add_apply, smul_apply, smul_eq_mul] at happ
        rw [happ]; ring
      rw [hdφ]
      by_cases h1 : ‖x‖ ≤ 2 * r₀
      · have hχ1 : chiOuter R x = 1 := chiOuter_eq_one_of_le hR_pos (by linarith)
        have hdχ0 : fderiv ℝ (chiOuter R) x = 0 :=
          fderiv_chiOuter_eq_zero_of_lt hR_pos (by linarith)
        simp [hχ1, hdχ0]
      · push Not at h1
        have hη1 : η x = 1 := etaInner_eq_one_of_le hr₀ (by simpa using h1.le)
        have hdη0 : fderiv ℝ η x = 0 := fderiv_etaInner_eq_zero_of_gt hr₀ (by simpa using h1)
        simp [hη1, hdη0]
    have hint_i : ∀ i : Fin 3,
        Integrable (fun x => fderiv ℝ (fun z => φR z * F_vec i z) x (eb i)) volume := fun i => by
      have hcd := hφR_cd.mul (hF_cd i)
      have hcs : HasCompactSupport (fun x => fderiv ℝ (fun z => φR z * F_vec i z) x (eb i)) := by
        refine (hφR_supp.mul_right (f' := F_vec i)).mono' fun x hx => ?_
        by_contra hnot
        have hz : (fun z => φR z * F_vec i z) =ᶠ[𝓝 x] 0 := by
          filter_upwards
            [(isClosed_tsupport (fun z => φR z * F_vec i z)).isOpen_compl.mem_nhds hnot]
            with z hz
          exact image_eq_zero_of_notMem_tsupport (f := fun z => φR z * F_vec i z) hz
        have hdf : fderiv ℝ (fun z => φR z * F_vec i z) x = 0 := by rw [hz.fderiv_eq]; simp
        exact hx (by simp [hdf])
      exact ((hcd.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).integrable_of_hasCompactSupport hcs
    calc ∫ x : E3, ∑ i : Fin 3,
            (fderiv ℝ η x (eb i) * F_vec i x + fderiv ℝ (chiOuter R) x (eb i) * F_vec i x) ∂volume
        = ∫ x : E3, ∑ i : Fin 3, fderiv ℝ (fun z => φR z * F_vec i z) x (eb i) ∂volume :=
          integral_congr_ae (ae_of_all _ fun x => (hpt x).symm)
      _ = ∑ i : Fin 3, ∫ x : E3, fderiv ℝ (fun z => φR z * F_vec i z) x (eb i) ∂volume :=
          integral_fin3_sum hint_i
      _ = 0 := by simp [hdiv_tot]
  -- Split into inner flux and outer flux
  have hint_in :
      Integrable (fun x : E3 => ∑ i : Fin 3, fderiv ℝ η x (eb i) * F_vec i x) volume := by
    refine integrable_fin3_sum fun i => ?_
    have hcs : HasCompactSupport (fun x => fderiv ℝ η x (eb i)) :=
      (hasCompactSupport_fderiv_etaInner 0 hr₀).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (eb i)) rfl
    exact (((hη_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
      (hF_cd i).continuous).integrable_of_hasCompactSupport hcs.mul_right
  have hint_out : Integrable (fun x : E3 =>
      ∑ i : Fin 3, fderiv ℝ (chiOuter R) x (eb i) * F_vec i x) volume := by
    refine integrable_fin3_sum fun i => ?_
    have hcs : HasCompactSupport (fun x => fderiv ℝ (chiOuter R) x (eb i)) :=
      (hasCompactSupport_fderiv_chiOuter hR_pos).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (eb i)) rfl
    exact ((((contDiff_chiOuter hR_pos).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).mul (hF_cd i).continuous).integrable_of_hasCompactSupport hcs.mul_right
  simp_rw [Finset.sum_add_distrib] at hdiv_sum
  rw [integral_add hint_in hint_out] at hdiv_sum
  -- Express outer flux in terms of `wOuter R x * (starRingEnd ℂ (u x) * ∂_r u x).im`
  have hflux_pt : ∀ x : E3,
      (∑ i : Fin 3, fderiv ℝ (chiOuter R) x (eb i) * F_vec i x).im =
        -2 * (wOuter R x * (starRingEnd ℂ (u x) * fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x)).im) := by
    intro x
    by_cases hlt : ‖x‖ < R
    · simp [fderiv_chiOuter_eq_zero_of_lt hR_pos hlt, wOuter_eq_zero_of_lt hR_pos hlt]
    · push Not at hlt
      have hx0 : x ≠ 0 := fun h => by subst h; simp at hlt; linarith
      have hr0_le : r₀ ≤ ‖x‖ := by linarith
      have heq := huext_eq x hr0_le
      have hsum_eq : ∑ i : Fin 3, fderiv ℝ (chiOuter R) x (eb i) * F_vec i x =
          -((wOuter R x : ℂ) * (starRingEnd ℂ (u x) * fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) -
            u x * starRingEnd ℂ (fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x)))) := by
        have hdecomp : (‖x‖⁻¹ : ℝ) • x = ∑ i : Fin 3, (x i / ‖x‖) • eb i := by
          ext j
          simp [eb, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
            Pi.single_apply, div_eq_inv_mul]
        have hterm : ∀ i : Fin 3, fderiv ℝ (chiOuter R) x (eb i) * F_vec i x =
            -(wOuter R x : ℂ) *
              (starRingEnd ℂ (u x) * (((x i / ‖x‖ : ℝ) : ℂ) * fderiv ℝ u x (eb i)) -
                u x * starRingEnd ℂ (((x i / ‖x‖ : ℝ) : ℂ) * fderiv ℝ u x (eb i))) := by
          intro i
          rw [fderiv_chiOuter_apply hR_pos hx0 (eb i), real_inner_comm, inner_eb]
          simp only [F_vec, heq.self_of_nhds, heq.fderiv_eq, map_mul, Complex.conj_ofReal]
          push_cast; ring
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum]
        have hs : ∑ i : Fin 3, (((x i / ‖x‖ : ℝ) : ℂ) * fderiv ℝ u x (eb i)) =
            fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) := by
          rw [hdecomp, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, Complex.real_smul]
        rw [hs]; ring
      rw [hsum_eq]
      have him : ∀ z : ℂ, (z - starRingEnd ℂ z).im = 2 * z.im := fun z => by
        simp [Complex.sub_im, Complex.conj_im]; ring
      have hconj_eq : u x * starRingEnd ℂ (fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x)) =
          starRingEnd ℂ (starRingEnd ℂ (u x) * fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x)) := by
        simp [map_mul]
      rw [hconj_eq, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, him]
      ring
  have hflux_int : ∫ x : E3, wOuter R x *
      (starRingEnd ℂ (u x) * fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x)).im ∂volume = C₀ := by
    have him_eq : (∫ x : E3, ∑ i : Fin 3, fderiv ℝ (chiOuter R) x (eb i) * F_vec i x ∂volume).im =
        -2 * ∫ x : E3, wOuter R x *
          (starRingEnd ℂ (u x) * fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x)).im ∂volume := by
      change Complex.imCLM (∫ x : E3, ∑ i : Fin 3,
        fderiv ℝ (chiOuter R) x (eb i) * F_vec i x ∂volume) = _
      rw [← Complex.imCLM.integral_comp_comm hint_out]
      simp_rw [Complex.imCLM_apply, hflux_pt, integral_const_mul]
    have hsum_im := congrArg Complex.im hdiv_sum
    rw [Complex.add_im, Complex.zero_im, him_eq] at hsum_im
    simp only [C₀]
    linarith
  -- Step 2: Pointwise identity `k² w_R ‖u‖² ≤ w_R ‖∂_r u - I k u‖² + 2 k w_R Im(ū ∂_r u)`
  have hpt_L2 : ∀ x : E3,
      k ^ 2 * (wOuter R x * ‖u x‖ ^ 2) ≤
        wOuter R x * ‖fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x‖ ^ 2 +
        2 * k * (wOuter R x * (starRingEnd ℂ (u x) * fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x)).im) := by
    intro x
    have hw : 0 ≤ wOuter R x := wOuter_nonneg hR_pos x
    set a := fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x)
    set b := u x
    have hident : ‖a - Complex.I * k * b‖ ^ 2 =
        ‖a‖ ^ 2 + k ^ 2 * ‖b‖ ^ 2 - 2 * k * (starRingEnd ℂ b * a).im := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    nlinarith [sq_nonneg ‖a‖]
  -- Integrability of the three pieces (all continuous with compact support in `closedBall 0 (2R)`)
  have hcont_w : Continuous (wOuter R) := by
    have hcont_d : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
    exact (hcont_d.comp (continuous_const.sub (continuous_norm.div_const R))).div_const R
  have hsupp_w : HasCompactSupport (wOuter R) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R)) ?_
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    exact hx (wOuter_eq_zero_of_gt hR_pos hgt)
  have hint_u2 : Integrable (fun x : E3 => wOuter R x * ‖u x‖ ^ 2) volume := by
    have hcont : Continuous (fun x : E3 => wOuter R x * ‖u x‖ ^ 2) := by
      rw [continuous_iff_continuousAt]; intro x
      by_cases hlt : ‖x‖ < R
      · have hopen : IsOpen {z : E3 | ‖z‖ < R} := isOpen_lt continuous_norm continuous_const
        have heq : (fun z => wOuter R z * ‖u z‖ ^ 2) =ᶠ[𝓝 x] 0 :=
          Filter.Eventually.mono (hopen.mem_nhds hlt) fun z hz => by
            simp [wOuter_eq_zero_of_lt hR_pos hz]
        exact continuousAt_const.congr heq.symm
      · push Not at hlt
        have hxy : x ≠ y := fun h => by subst h; linarith
        exact hcont_w.continuousAt.mul
          (((hu_cd.contDiffAt (isOpen_ne.mem_nhds hxy)).continuousAt.norm).pow 2)
    exact hcont.integrable_of_hasCompactSupport hsupp_w.mul_right
  have hint_som2 : Integrable (fun x : E3 =>
      wOuter R x * ‖fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x‖ ^ 2) volume := by
    have hcont : Continuous (fun x : E3 =>
        wOuter R x * ‖fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x‖ ^ 2) := by
      rw [continuous_iff_continuousAt]; intro x
      by_cases hlt : ‖x‖ < R
      · have hopen : IsOpen {z : E3 | ‖z‖ < R} := isOpen_lt continuous_norm continuous_const
        have heq : (fun z => wOuter R z *
            ‖fderiv ℝ u z ((‖z‖⁻¹ : ℝ) • z) - Complex.I * k * u z‖ ^ 2) =ᶠ[𝓝 x] 0 :=
          Filter.Eventually.mono (hopen.mem_nhds hlt) fun z hz => by
            simp [wOuter_eq_zero_of_lt hR_pos hz]
        exact continuousAt_const.congr heq.symm
      · push Not at hlt
        have hxy : x ≠ y := fun h => by subst h; linarith
        have hx0 : x ≠ 0 := fun h => by subst h; simp at hlt; linarith
        have hu_at := hu_cd.contDiffAt (isOpen_ne.mem_nhds hxy)
        have hdir : ContinuousAt (fun z : E3 => (‖z‖⁻¹ : ℝ) • z) x :=
          (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx0)).smul continuousAt_id
        have hdf : ContinuousAt (fun z : E3 => fderiv ℝ u z ((‖z‖⁻¹ : ℝ) • z)) x :=
          ((hu_at.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).continuousAt_fderiv
            one_ne_zero).clm_apply
            hdir
        exact hcont_w.continuousAt.mul
          (((hdf.sub (continuousAt_const.mul hu_at.continuousAt)).norm).pow 2)
    exact hcont.integrable_of_hasCompactSupport hsupp_w.mul_right
  have hint_im : Integrable (fun x : E3 =>
      wOuter R x * (starRingEnd ℂ (u x) * fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x)).im) volume := by
    have hcont : Continuous (fun x : E3 =>
        wOuter R x * (starRingEnd ℂ (u x) * fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x)).im) := by
      rw [continuous_iff_continuousAt]; intro x
      by_cases hlt : ‖x‖ < R
      · have hopen : IsOpen {z : E3 | ‖z‖ < R} := isOpen_lt continuous_norm continuous_const
        have heq : (fun z => wOuter R z *
            (starRingEnd ℂ (u z) * fderiv ℝ u z ((‖z‖⁻¹ : ℝ) • z)).im) =ᶠ[𝓝 x] 0 :=
          Filter.Eventually.mono (hopen.mem_nhds hlt) fun z hz => by
            simp [wOuter_eq_zero_of_lt hR_pos hz]
        exact continuousAt_const.congr heq.symm
      · push Not at hlt
        have hxy : x ≠ y := fun h => by subst h; linarith
        have hx0 : x ≠ 0 := fun h => by subst h; simp at hlt; linarith
        have hu_at := hu_cd.contDiffAt (isOpen_ne.mem_nhds hxy)
        have hdir : ContinuousAt (fun z : E3 => (‖z‖⁻¹ : ℝ) • z) x :=
          (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx0)).smul continuousAt_id
        have hdf : ContinuousAt (fun z : E3 => fderiv ℝ u z ((‖z‖⁻¹ : ℝ) • z)) x :=
          ((hu_at.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).continuousAt_fderiv
            one_ne_zero).clm_apply
            hdir
        exact hcont_w.continuousAt.mul (Complex.continuous_im.continuousAt.comp
          ((Complex.conjCLE.continuous.continuousAt.comp hu_at.continuousAt).mul hdf))
    exact hcont.integrable_of_hasCompactSupport hsupp_w.mul_right
  -- Bound `∫ w_R ‖∂_r u - I k u‖² ≤ B * (32/3 π)`
  have hsom_int_bd : ∫ x : E3,
      wOuter R x * ‖fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x‖ ^ 2 ∂volume ≤
      B * (32 / 3 * Real.pi) := by
    have h1 : ∫ x : E3,
        wOuter R x * ‖fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x‖ ^ 2 ∂volume =
        ∫ x in Metric.ball (0 : E3) (2 * R),
          wOuter R x * ‖fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x‖ ^ 2 ∂volume := by
      rw [← setIntegral_univ, ← integral_indicator MeasurableSet.univ,
        ← integral_indicator Metric.isOpen_ball.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ Metric.ball (0 : E3) (2 * R)
      · simp [hx]
      · simp only [Set.indicator_of_notMem hx, Set.indicator_univ]
        simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx
        by_cases hgt : 2 * R < ‖x‖
        · simp [wOuter_eq_zero_of_gt hR_pos hgt]
        · have heq : ‖x‖ = 2 * R := le_antisymm (not_lt.mp hgt) hx
          have hdz : deriv Real.smoothTransition (2 - ‖x‖ / R) = 0 := by
            rw [heq, show 2 - 2 * R / R = 0 by field_simp [hR_pos.ne']; ring]
            have hcont : Continuous (deriv Real.smoothTransition) :=
              (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
            have hlim0 : Tendsto (deriv Real.smoothTransition) (𝓝[<] 0)
                (𝓝 (deriv Real.smoothTransition 0)) :=
              hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hlim_z : Tendsto (deriv Real.smoothTransition) (𝓝[<] 0) (𝓝 0) :=
              tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht =>
                (deriv_smoothTransition_eq_zero_of_lt ht).symm)
            exact tendsto_nhds_unique hlim0 hlim_z
          simp [wOuter, hdz]
    rw [h1]
    have hbd_pt : ∀ x ∈ Metric.ball (0 : E3) (2 * R),
        ‖wOuter R x * ‖fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x‖ ^ 2‖ ≤ B / R ^ 3 := by
      intro x _
      by_cases hlt : ‖x‖ < R
      · rw [wOuter_eq_zero_of_lt hR_pos hlt, zero_mul, norm_zero]; positivity
      · push Not at hlt
        have hxR₀ : R₀ ≤ ‖x‖ :=
          le_trans ((le_max_left _ _).trans (le_max_left _ _)) (le_trans hR hlt)
        have hsom_x := hR₀ ‖x‖ hxR₀ x rfl
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x)] at hsom_x
        have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR_pos hlt
        have hsom_le : ‖fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x‖ ≤ 1 / R := by
          have h1 : ‖fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x‖ ≤ 1 / ‖x‖ := by
            rw [le_div_iff₀ hx_pos, mul_comm]; exact hsom_x.le
          exact h1.trans (div_le_div_of_nonneg_left zero_le_one hR_pos hlt)
        have hw_le : wOuter R x ≤ B / R := by
          simp only [wOuter]
          exact div_le_div_of_nonneg_right
            ((le_abs_self _).trans (hB _)) hR_pos.le
        rw [Real.norm_of_nonneg (mul_nonneg (wOuter_nonneg hR_pos x) (sq_nonneg _))]
        calc wOuter R x * ‖fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x‖ ^ 2
            ≤ (B / R) * (1 / R) ^ 2 := by gcongr
          _ = B / R ^ 3 := by ring
    have hle_norm := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Metric.ball (0 : E3) (2 * R)) (C := B / R ^ 3) measure_ball_lt_top hbd_pt
    rw [Real.norm_eq_abs] at hle_norm
    have hle := (le_abs_self _).trans hle_norm
    refine hle.trans ?_
    rw [volume_ball_fin_three_real 0 (by positivity)]
    have hrew : B / R ^ 3 * (4 / 3 * Real.pi * (2 * R) ^ 3) = B * (32 / 3 * Real.pi) := by
      field_simp [hR_pos.ne']; ring
    exact le_of_eq hrew
  -- Combine into the `L²` bound
  have hint_le : ∫ x : E3, k ^ 2 * (wOuter R x * ‖u x‖ ^ 2) ∂volume ≤
      ∫ x : E3, (wOuter R x * ‖fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x‖ ^ 2 +
        2 * k * (wOuter R x * (starRingEnd ℂ (u x) * fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x)).im)) ∂volume :=
    integral_mono (hint_u2.const_mul _) (hint_som2.add (hint_im.const_mul _)) hpt_L2
  rw [integral_const_mul, integral_add hint_som2 (hint_im.const_mul _),
    integral_const_mul, hflux_int] at hint_le
  rw [le_div_iff₀ (pow_pos hk 2)]
  calc (∫ x : E3, wOuter R x * ‖u x‖ ^ 2 ∂volume) * k ^ 2
      = k ^ 2 * ∫ x : E3, wOuter R x * ‖u x‖ ^ 2 ∂volume := mul_comm _ _
    _ ≤ B * (32 / 3 * Real.pi) + 2 * k * C₀ := by linarith
    _ ≤ B * (32 / 3 * Real.pi) + 2 * k * |C₀| := by
        gcongr; exact le_abs_self C₀

private lemma uniqueness_sommerfeld {k : ℝ} (hk : 0 < k) (y : E3) {H : E3 → ℂ}
    (hH_cd : ContDiffOn ℝ ∞ H {y}ᶜ)
    (hH_dist : ∀ φ : E3 → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, H x * (Δ φ x + (k : ℂ) ^ 2 * φ x) ∂volume = -φ y)
    (hH_som : Tendsto (fun x : E3 =>
        (‖x‖ : ℂ) * (fderiv ℝ H x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * H x))
      (comap (fun x : E3 => ‖x‖) atTop) (𝓝 0)) :
    Set.EqOn H (greenFun k y) {y}ᶜ := by
  let u : E3 → ℂ := fun x => H x - greenFun k y x
  have hu_cd : ContDiffOn ℝ ∞ u {y}ᶜ := hH_cd.sub (contDiffOn_greenFun k y)
  have hu_helm : ∀ x : E3, x ≠ y → Δ u x + (k : ℂ) ^ 2 * u x = 0 :=
    helmholtz_diff_away k y hH_cd hH_dist
  have hu_som : Tendsto (fun x : E3 =>
      (‖x‖ : ℂ) * (fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x))
      (comap (fun x : E3 => ‖x‖) atTop) (𝓝 0) := by
    have hsub := hH_som.sub (sommerfeld_tendsto_greenFun hk y)
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    have hev : ∀ᶠ x : E3 in comap (fun x : E3 => ‖x‖) atTop, ‖y‖ + 1 ≤ ‖x‖ :=
      eventually_comap.mpr ((eventually_ge_atTop (‖y‖ + 1)).mono fun r hr x hx => hx ▸ hr)
    filter_upwards [hev] with x hx
    have hxy : x ≠ y := fun h => by subst h; linarith
    have hHd := (hH_cd.contDiffAt (isOpen_ne.mem_nhds hxy)).differentiableAt (by norm_num)
    have hGd := ((contDiffOn_greenFun k y).contDiffAt (isOpen_ne.mem_nhds hxy)).differentiableAt
      (by norm_num)
    have hdu : fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) =
        fderiv ℝ H x ((‖x‖⁻¹ : ℝ) • x) - fderiv ℝ (greenFun k y) x ((‖x‖⁻¹ : ℝ) • x) := by
      have h1 : HasFDerivAt u _ x := hHd.hasFDerivAt.sub hGd.hasFDerivAt
      exact congrArg (fun L => L ((‖x‖⁻¹ : ℝ) • x)) h1.fderiv
    simp only [u, hdu]; ring
  obtain ⟨M_u, R₁, hM_u, hR₁, hL2⟩ := weighted_L2_bound hk y hu_cd hu_helm hu_som
  obtain ⟨B, hB0, hB⟩ := deriv_smoothTransition_bdd
  -- Prove `u x₀ = 0` for every `x₀ ≠ y`
  intro x₀ hx₀
  have hxy₀ : x₀ ≠ y := hx₀
  apply sub_eq_zero.mp
  change u x₀ = 0
  let G₀ : E3 → ℂ := greenFun k x₀
  obtain ⟨C_G, hC_G, hG_som⟩ := sommerfeld_bound_greenFun hk x₀
  -- Step 1: For every `R > max R₁ (2 * (‖x₀‖ + ‖y‖ + 1))`, `u x₀` equals the outer shell integral
  have hrep : ∀ R : ℝ, max R₁ (2 * (‖x₀‖ + ‖y‖ + 1)) ≤ R →
      u x₀ = ∫ x : E3, ((wOuter R x : ℝ) : ℂ) *
        (G₀ x * (fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x) -
          u x * (fderiv ℝ G₀ x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * G₀ x)) ∂volume := by
    intro R hR
    have hR_pos : 0 < R := by
      linarith [le_max_right R₁ (2 * (‖x₀‖ + ‖y‖ + 1)), norm_nonneg x₀, norm_nonneg y]
    have hR_x₀ : 2 * ‖x₀‖ + 2 ≤ R := by
      linarith [le_max_right R₁ (2 * (‖x₀‖ + ‖y‖ + 1)), norm_nonneg y]
    have hR_y : 2 * ‖y‖ + 2 ≤ R := by
      linarith [le_max_right R₁ (2 * (‖x₀‖ + ‖y‖ + 1)), norm_nonneg x₀]
    let d₀ : ℝ := min (‖x₀ - y‖ / 2) (1 / 2)
    have hx₀y_pos : 0 < ‖x₀ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy₀)
    have hd₀ : 0 < d₀ := lt_min (by positivity) (by norm_num)
    let ε : ℕ → ℝ := fun n => d₀ / (4 * ((n : ℝ) + 1))
    have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by positivity
    -- Smooth extension `u_ext` of `u` and `G₀_ext` of `G₀` on the outer shell `R ≤ ‖x‖ ≤ 2R`
    let u_out : E3 → ℂ := fun x => etaInner y (1 / 4) x * u x
    have hu_out_cd : ContDiff ℝ 1 u_out :=
      (contDiff_etaInner_mul (by norm_num : (0 : ℝ) < 1 / 4) hu_cd).of_le (by norm_num)
    let G₀_out : E3 → ℂ := fun x => etaInner x₀ (1 / 4) x * G₀ x
    have hG₀_out_cd : ContDiff ℝ 1 G₀_out :=
      (contDiff_etaInner_mul (by norm_num : (0 : ℝ) < 1 / 4) (contDiffOn_greenFun k x₀)).of_le
        (by norm_num)
    -- Outer shell integral (constant in `n`)
    let I_out : ℂ := ∫ x : E3,
      u_out x * (Δ (chiOuter R) x * G₀_out x +
        2 * ∑ i : Fin 3, fderiv ℝ (chiOuter R) x (eb i) * fderiv ℝ G₀_out x (eb i)) ∂volume
    -- For each `n`, test `H` and `G` against `φ_n = chiOuter R * etaInner x₀ (ε n) * G₀`
    have hsplit_n : ∀ n : ℕ,
        (∫ x : E3, ∑ i : Fin 3,
          (u x * fderiv ℝ G₀ x (eb i) - G₀ x * fderiv ℝ u x (eb i)) *
            fderiv ℝ (etaInner x₀ (ε n)) x (eb i) ∂volume) + I_out = 0 := by
      intro n
      have h2ε : 2 * ε n ≤ d₀ / 2 := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h2 : 2 * (d₀ / (4 * ((n : ℝ) + 1))) = d₀ / (2 * ((n : ℝ) + 1)) := by
          field_simp; ring
        rw [show 2 * ε n = d₀ / (2 * ((n : ℝ) + 1)) from h2]
        exact div_le_div_of_nonneg_left hd₀.le (by positivity) (by linarith)
      let φn : E3 → ℂ := fun x => chiOuter R x * (etaInner x₀ (ε n) x * G₀ x)
      have hφn_cd : ContDiff ℝ ∞ φn :=
        (contDiff_chiOuter hR_pos).mul (contDiff_etaInner_mul (hε_pos n) (contDiffOn_greenFun k x₀))
      have hφn_supp : HasCompactSupport φn := (hasCompactSupport_chiOuter hR_pos).mul_right
      -- `Δ φn + k² φn` vanishes near `y` (since `χ_R = 1` and `η_ε = 1` near `y`)
      have hLφn_y : (fun x => Δ φn x + (k : ℂ) ^ 2 * φn x) =ᶠ[𝓝 y] 0 := by
        have hopen1 : IsOpen {z : E3 | ‖z‖ < R} := isOpen_lt continuous_norm continuous_const
        have hopen2 : IsOpen {z : E3 | 2 * ε n < ‖z - x₀‖} :=
          isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
        have hy1 : ‖y‖ < R := by linarith [norm_nonneg y]
        have hy2 : 2 * ε n < ‖y - x₀‖ := by
          rw [norm_sub_rev]
          have : d₀ ≤ ‖x₀ - y‖ / 2 := min_le_left _ _
          linarith
        have hopen_y : {z : E3 | ‖z‖ < R} ∩ {z : E3 | 2 * ε n < ‖z - x₀‖} ∈ 𝓝 y :=
          Filter.inter_mem (hopen1.mem_nhds hy1) (hopen2.mem_nhds hy2)
        filter_upwards [hopen_y] with z ⟨hz1, hz2⟩
        have hφ_eq : φn =ᶠ[𝓝 z] G₀ := by
          filter_upwards [Filter.inter_mem (hopen1.mem_nhds hz1) (hopen2.mem_nhds hz2)]
            with w ⟨hw1, hw2⟩
          simp [φn, chiOuter_eq_one_of_le hR_pos hw1.le, etaInner_eq_one_of_le (hε_pos n) hw2.le]
        have hlap_eq := (InnerProductSpace.laplacian_congr_nhds hφ_eq).self_of_nhds
        have hzx₀ : z ≠ x₀ := fun h => by subst h; simp at hz2; linarith [hε_pos n]
        rw [hlap_eq, hφ_eq.self_of_nhds]
        exact helmholtz_greenFun k hzx₀
      -- Hence `∫ u * (Δ φn + k² φn) = 0`
      have hu_int0 : ∫ x : E3, u x * (Δ φn x + (k : ℂ) ^ 2 * φn x) ∂volume = 0 := by
        have hH_eq := hH_dist φn hφn_cd hφn_supp
        have hG_eq := distributional_helmholtz_greenFun k y φn hφn_cd hφn_supp
        have hLφn_cont : Continuous (fun z : E3 => Δ φn z + (k : ℂ) ^ 2 * φn z) :=
          (continuous_laplacian (hφn_cd.of_le (by norm_num))).add
            (continuous_const.mul hφn_cd.continuous)
        have hLφn_supp : HasCompactSupport (fun z : E3 => Δ φn z + (k : ℂ) ^ 2 * φn z) := by
          refine hφn_supp.mono' fun z hz => ?_
          by_contra hnot
          have h0 : φn =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isClosed_tsupport φn).isOpen_compl.mem_nhds hnot] with w hw
            exact image_eq_zero_of_notMem_tsupport hw
          have hlap0 : Δ φn z = 0 := laplacian_eq_zero_of_eventuallyEq_const h0
          exact hz (by simp [hlap0, h0.self_of_nhds])
        have hint_of_cd : ∀ f : E3 → ℂ, ContDiffOn ℝ ∞ f {y}ᶜ →
            Integrable (fun z => f z * (Δ φn z + (k : ℂ) ^ 2 * φn z)) volume := by
          intro f hf
          have hcont : Continuous (fun z => f z * (Δ φn z + (k : ℂ) ^ 2 * φn z)) := by
            rw [continuous_iff_continuousAt]; intro z
            by_cases hzy : z = y
            · rw [hzy]
              have heq : (fun w => f w * (Δ φn w + (k : ℂ) ^ 2 * φn w)) =ᶠ[𝓝 y] 0 :=
                hLφn_y.mono fun w hw => by simp [hw]
              exact continuousAt_const.congr heq.symm
            · exact (hf.contDiffAt (isOpen_ne.mem_nhds hzy)).continuousAt.mul hLφn_cont.continuousAt
          exact hcont.integrable_of_hasCompactSupport hLφn_supp.mul_left
        have heq_sub : (fun z => u z * (Δ φn z + (k : ℂ) ^ 2 * φn z)) =
            fun z => H z * (Δ φn z + (k : ℂ) ^ 2 * φn z) -
              greenFun k y z * (Δ φn z + (k : ℂ) ^ 2 * φn z) := by
          funext z; simp [u, sub_mul]
        rw [heq_sub,
          integral_sub (hint_of_cd H hH_cd) (hint_of_cd (greenFun k y) (contDiffOn_greenFun k y)),
          hH_eq, hG_eq]
        simp
      -- Split `u * (Δ φn + k² φn)` into inner shell + outer shell
      let u_in : E3 → ℂ := fun x => etaInner y (d₀ / 4) x * u x
      have hu_in_cd : ContDiff ℝ 1 u_in :=
        (contDiff_etaInner_mul (by positivity : 0 < d₀ / 4) hu_cd).of_le (by norm_num)
      let G₀_in : E3 → ℂ := fun x => etaInner x₀ (ε n / 4) x * G₀ x
      have hG₀_in_cd : ContDiff ℝ 1 G₀_in :=
        (contDiff_etaInner_mul (by positivity : 0 < ε n / 4) (contDiffOn_greenFun k x₀)).of_le
          (by norm_num)
      have hpt_split : ∀ x : E3,
          u x * (Δ φn x + (k : ℂ) ^ 2 * φn x) =
            u_in x * (Δ (etaInner x₀ (ε n)) x * G₀_in x +
              2 * ∑ i : Fin 3, fderiv ℝ (etaInner x₀ (ε n)) x (eb i) * fderiv ℝ G₀_in x (eb i)) +
            u_out x * (Δ (chiOuter R) x * G₀_out x +
              2 * ∑ i : Fin 3, fderiv ℝ (chiOuter R) x (eb i) * fderiv ℝ G₀_out x (eb i)) := by
        intro x
        by_cases hin : ‖x - x₀‖ < 2 * ε n + d₀ / 4
        · -- Near `x₀`: `chiOuter R = 1` near `x`, `u_in = u` near `x`
          have hxR : ‖x‖ < R := by
            have : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
              calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
                _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
            have : d₀ ≤ 1 / 2 := min_le_right _ _
            linarith
          have hopenR : IsOpen {z : E3 | ‖z‖ < R} := isOpen_lt continuous_norm continuous_const
          have hχ1 : chiOuter R =ᶠ[𝓝 x] 1 :=
            Filter.Eventually.mono (hopenR.mem_nhds hxR) fun z hz =>
              chiOuter_eq_one_of_le hR_pos hz.le
          have hdχ0 : fderiv ℝ (chiOuter R) x = 0 := by rw [hχ1.fderiv_eq]; simp
          have hlap_χ0 : Δ (chiOuter R) x = 0 := laplacian_eq_zero_of_eventuallyEq_const hχ1
          have hφ_eq : φn =ᶠ[𝓝 x] fun z => etaInner x₀ (ε n) z * G₀ z :=
            hχ1.mono fun z hz => by simp [φn, hz]
          have hlap_φ := (InnerProductSpace.laplacian_congr_nhds hφ_eq).self_of_nhds
          have hxy_gt : d₀ / 2 < ‖x - y‖ := by
            have htri : ‖x₀ - y‖ ≤ ‖x - x₀‖ + ‖x - y‖ := by
              calc ‖x₀ - y‖ = ‖(x - y) - (x - x₀)‖ := by abel_nf
                _ ≤ ‖x - y‖ + ‖x - x₀‖ := norm_sub_le _ _
                _ = ‖x - x₀‖ + ‖x - y‖ := add_comm _ _
            have : d₀ ≤ ‖x₀ - y‖ / 2 := min_le_left _ _
            linarith
          have hu_in_eq : u_in x = u x := by
            have h2 : 2 * (d₀ / 4) ≤ ‖x - y‖ := by linarith
            simp [u_in, etaInner_eq_one_of_le (by positivity : 0 < d₀ / 4) h2]
          rw [hlap_χ0, hdχ0, hu_in_eq]
          simp only [zero_mul, zero_apply, Finset.sum_const_zero, mul_zero,
            add_zero]
          by_cases hlt : ‖x - x₀‖ < ε n
          · have hopen_lt : IsOpen {z : E3 | ‖z - x₀‖ < ε n} :=
              isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
            have hη0 : etaInner x₀ (ε n) =ᶠ[𝓝 x] 0 :=
              Filter.Eventually.mono (hopen_lt.mem_nhds hlt) fun z hz =>
                etaInner_eq_zero_of_le (hε_pos n) hz.le
            have hφ0 : φn =ᶠ[𝓝 x] 0 := hφ_eq.trans (hη0.mono fun z hz => by simp [hz])
            have hlap0 : Δ φn x = 0 := laplacian_eq_zero_of_eventuallyEq_const hφ0
            have hlap_η0 : Δ (etaInner x₀ (ε n)) x = 0 :=
              laplacian_eq_zero_of_eventuallyEq_const hη0
            have hdη0 : fderiv ℝ (etaInner x₀ (ε n)) x = 0 := by rw [hη0.fderiv_eq]; simp
            simp [hlap0, hφ0.self_of_nhds, hlap_η0, hdη0]
          · push Not at hlt
            have hxx₀ : x ≠ x₀ := fun h => by subst h; simp at hlt; linarith [hε_pos n]
            have hopen_gt : IsOpen {z : E3 | ε n / 2 < ‖z - x₀‖} :=
              isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
            have hGeq : G₀_in =ᶠ[𝓝 x] G₀ :=
              Filter.Eventually.mono
                (hopen_gt.mem_nhds (by change ε n / 2 < ‖x - x₀‖; linarith [hε_pos n]))
                fun z (hz : ε n / 2 < ‖z - x₀‖) => by
                  have h2 : 2 * (ε n / 4) ≤ ‖z - x₀‖ := by linarith
                  dsimp only [G₀_in]
                  rw [etaInner_eq_one_of_le (by positivity : 0 < ε n / 4) h2, one_mul]
            have hlm := laplacian_mul_at
              ((contDiff_etaInner x₀ (hε_pos n)).contDiffAt.of_le (by norm_num))
              (((contDiffOn_greenFun k x₀).contDiffAt
                (isOpen_ne.mem_nhds hxx₀)).of_le (by norm_num))
            have hhelm := helmholtz_greenFun k hxx₀
            rw [hlap_φ, hφ_eq.self_of_nhds, hlm, hGeq.self_of_nhds, hGeq.fderiv_eq]
            linear_combination u x * etaInner x₀ (ε n) x * hhelm
        · push Not at hin
          -- Outside `x₀`: `etaInner x₀ (ε n) = 1` near `x`
          have hopen_η : IsOpen {z : E3 | 2 * ε n < ‖z - x₀‖} :=
            isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
          have hη1 : etaInner x₀ (ε n) =ᶠ[𝓝 x] 1 :=
            Filter.Eventually.mono (hopen_η.mem_nhds (by change 2 * ε n < ‖x - x₀‖; linarith))
              fun z hz => etaInner_eq_one_of_le (hε_pos n) hz.le
          have hdη0 : fderiv ℝ (etaInner x₀ (ε n)) x = 0 := by rw [hη1.fderiv_eq]; simp
          have hlap_η0 : Δ (etaInner x₀ (ε n)) x = 0 := laplacian_eq_zero_of_eventuallyEq_const hη1
          have hφ_eq : φn =ᶠ[𝓝 x] fun z => chiOuter R z * G₀ z :=
            hη1.mono fun z hz => by simp [φn, hz]
          have hlap_φ := (InnerProductSpace.laplacian_congr_nhds hφ_eq).self_of_nhds
          rw [hlap_η0, hdη0]
          simp only [zero_mul, zero_apply, Finset.sum_const_zero, mul_zero,
            add_zero, zero_add]
          by_cases hltR : ‖x‖ < R
          · have hopenR : IsOpen {z : E3 | ‖z‖ < R} := isOpen_lt continuous_norm continuous_const
            have hχ1 : chiOuter R =ᶠ[𝓝 x] 1 :=
              Filter.Eventually.mono (hopenR.mem_nhds hltR) fun z hz =>
                chiOuter_eq_one_of_le hR_pos hz.le
            have hdχ0 : fderiv ℝ (chiOuter R) x = 0 := by rw [hχ1.fderiv_eq]; simp
            have hlap_χ0 : Δ (chiOuter R) x = 0 := laplacian_eq_zero_of_eventuallyEq_const hχ1
            have hφ_G : φn =ᶠ[𝓝 x] G₀ := hφ_eq.trans (hχ1.mono fun z hz => by simp [hz])
            have hxx₀ : x ≠ x₀ := fun h => by subst h; simp at hin; linarith [hε_pos n]
            rw [(InnerProductSpace.laplacian_congr_nhds hφ_G).self_of_nhds, hφ_G.self_of_nhds,
              helmholtz_greenFun k hxx₀, hlap_χ0, hdχ0]
            simp
          · push Not at hltR
            have hxx₀ : x ≠ x₀ := fun h => by subst h; simp at hin; linarith [hε_pos n]
            have hopen_x₀ : IsOpen {z : E3 | (1 / 2 : ℝ) < ‖z - x₀‖} :=
              isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
            have hgt_x₀ : (1 / 2 : ℝ) < ‖x - x₀‖ := by
              have : ‖x‖ - ‖x₀‖ ≤ ‖x - x₀‖ := norm_sub_norm_le x x₀
              linarith
            have hGeq : G₀_out =ᶠ[𝓝 x] G₀ :=
              Filter.Eventually.mono (hopen_x₀.mem_nhds hgt_x₀)
                fun z (hz : (1 / 2 : ℝ) < ‖z - x₀‖) => by
                  have h2 : 2 * (1 / 4 : ℝ) ≤ ‖z - x₀‖ := by linarith
                  dsimp only [G₀_out]
                  rw [etaInner_eq_one_of_le (by norm_num : (0 : ℝ) < 1 / 4) h2, one_mul]
            have hu_out_eq : u_out x = u x := by
              have h1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
              have h2 : 2 * (1 / 4 : ℝ) ≤ ‖x - y‖ := by linarith
              dsimp only [u_out]
              rw [etaInner_eq_one_of_le (by norm_num : (0 : ℝ) < 1 / 4) h2, one_mul]
            have hlm := laplacian_mul_at
              ((contDiff_chiOuter hR_pos).contDiffAt.of_le (by norm_num))
              (((contDiffOn_greenFun k x₀).contDiffAt
                (isOpen_ne.mem_nhds hxx₀)).of_le (by norm_num))
            have hhelm := helmholtz_greenFun k hxx₀
            rw [hlap_φ, hφ_eq.self_of_nhds, hlm, hGeq.self_of_nhds, hGeq.fderiv_eq, hu_out_eq]
            linear_combination u x * chiOuter R x * hhelm
      -- Integrate `hpt_split` and apply `integral_shell_ibp` to the inner shell
      have hint_inner : Integrable (fun x : E3 =>
          u_in x * (Δ (etaInner x₀ (ε n)) x * G₀_in x +
            2 * ∑ i : Fin 3, fderiv ℝ (etaInner x₀ (ε n)) x (eb i) * fderiv ℝ G₀_in x (eb i)))
          volume := by
        have hlap_cont : Continuous (Δ (etaInner x₀ (ε n))) :=
          continuous_laplacian ((contDiff_etaInner x₀ (hε_pos n)).of_le (by norm_num))
        have hsum_cont : Continuous (fun x : E3 =>
            ∑ i : Fin 3, fderiv ℝ (etaInner x₀ (ε n)) x (eb i) * fderiv ℝ G₀_in x (eb i)) := by
          have ht : ∀ i : Fin 3, Continuous (fun x : E3 =>
              fderiv ℝ (etaInner x₀ (ε n)) x (eb i) * fderiv ℝ G₀_in x (eb i)) := fun i =>
            (((contDiff_etaInner x₀ (hε_pos n)).continuous_fderiv (by norm_num)).clm_apply
              continuous_const).mul ((hG₀_in_cd.continuous_fderiv one_ne_zero).clm_apply
                continuous_const)
          have hfun : (fun x : E3 => ∑ i : Fin 3,
              fderiv ℝ (etaInner x₀ (ε n)) x (eb i) * fderiv ℝ G₀_in x (eb i)) = fun x =>
              (fderiv ℝ (etaInner x₀ (ε n)) x (eb 0) * fderiv ℝ G₀_in x (eb 0) +
               fderiv ℝ (etaInner x₀ (ε n)) x (eb 1) * fderiv ℝ G₀_in x (eb 1)) +
               fderiv ℝ (etaInner x₀ (ε n)) x (eb 2) * fderiv ℝ G₀_in x (eb 2) := by
            funext x; exact Fin.sum_univ_three _
          rw [hfun]; exact ((ht 0).add (ht 1)).add (ht 2)
        have hcont : Continuous (fun x : E3 =>
            u_in x * (Δ (etaInner x₀ (ε n)) x * G₀_in x +
              2 * ∑ i : Fin 3, fderiv ℝ (etaInner x₀ (ε n)) x (eb i) * fderiv ℝ G₀_in x (eb i))) :=
          hu_in_cd.continuous.mul ((hlap_cont.mul hG₀_in_cd.continuous).add
            (continuous_const.mul hsum_cont))
        have hcs : HasCompactSupport (fun x : E3 =>
            u_in x * (Δ (etaInner x₀ (ε n)) x * G₀_in x +
              2 * ∑ i : Fin 3,
                fderiv ℝ (etaInner x₀ (ε n)) x (eb i) * fderiv ℝ G₀_in x (eb i))) := by
          refine HasCompactSupport.of_support_subset_isCompact
            (isCompact_closedBall x₀ (2 * ε n)) ?_
          intro x hx
          simp only [Metric.mem_closedBall, dist_eq_norm]
          by_contra hgt; push Not at hgt
          have hopen : IsOpen {z : E3 | 2 * ε n < ‖z - x₀‖} :=
            isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
          have hη1 : etaInner x₀ (ε n) =ᶠ[𝓝 x] 1 :=
            Filter.Eventually.mono (hopen.mem_nhds hgt) fun z hz =>
              etaInner_eq_one_of_le (hε_pos n) hz.le
          have hd0 : fderiv ℝ (etaInner x₀ (ε n)) x = 0 := by rw [hη1.fderiv_eq]; simp
          have hlap0 : Δ (etaInner x₀ (ε n)) x = 0 := laplacian_eq_zero_of_eventuallyEq_const hη1
          exact hx (by simp [hlap0, hd0])
        exact hcont.integrable_of_hasCompactSupport hcs
      have hint_outer : Integrable (fun x : E3 =>
          u_out x * (Δ (chiOuter R) x * G₀_out x +
            2 * ∑ i : Fin 3, fderiv ℝ (chiOuter R) x (eb i) * fderiv ℝ G₀_out x (eb i)))
          volume := by
        have hlap_cont : Continuous (Δ (chiOuter R)) :=
          continuous_laplacian ((contDiff_chiOuter hR_pos).of_le (by norm_num))
        have hsum_cont : Continuous (fun x : E3 =>
            ∑ i : Fin 3, fderiv ℝ (chiOuter R) x (eb i) * fderiv ℝ G₀_out x (eb i)) := by
          have ht : ∀ i : Fin 3, Continuous (fun x : E3 =>
              fderiv ℝ (chiOuter R) x (eb i) * fderiv ℝ G₀_out x (eb i)) := fun i =>
            (((contDiff_chiOuter hR_pos).continuous_fderiv (by norm_num)).clm_apply
              continuous_const).mul ((hG₀_out_cd.continuous_fderiv one_ne_zero).clm_apply
                continuous_const)
          have hfun : (fun x : E3 => ∑ i : Fin 3,
              fderiv ℝ (chiOuter R) x (eb i) * fderiv ℝ G₀_out x (eb i)) = fun x =>
              (fderiv ℝ (chiOuter R) x (eb 0) * fderiv ℝ G₀_out x (eb 0) +
               fderiv ℝ (chiOuter R) x (eb 1) * fderiv ℝ G₀_out x (eb 1)) +
               fderiv ℝ (chiOuter R) x (eb 2) * fderiv ℝ G₀_out x (eb 2) := by
            funext x; exact Fin.sum_univ_three _
          rw [hfun]; exact ((ht 0).add (ht 1)).add (ht 2)
        have hcont : Continuous (fun x : E3 =>
            u_out x * (Δ (chiOuter R) x * G₀_out x +
              2 * ∑ i : Fin 3, fderiv ℝ (chiOuter R) x (eb i) * fderiv ℝ G₀_out x (eb i))) :=
          hu_out_cd.continuous.mul ((hlap_cont.mul hG₀_out_cd.continuous).add
            (continuous_const.mul hsum_cont))
        have hcs : HasCompactSupport (fun x : E3 =>
            u_out x * (Δ (chiOuter R) x * G₀_out x +
              2 * ∑ i : Fin 3, fderiv ℝ (chiOuter R) x (eb i) * fderiv ℝ G₀_out x (eb i))) := by
          refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R)) ?_
          intro x hx
          simp only [Metric.mem_closedBall, dist_zero_right]
          by_contra hgt; push Not at hgt
          have hopen : IsOpen {z : E3 | 2 * R < ‖z‖} := isOpen_lt continuous_const continuous_norm
          have hχ0 : chiOuter R =ᶠ[𝓝 x] 0 :=
            Filter.Eventually.mono (hopen.mem_nhds hgt) fun z hz =>
              chiOuter_eq_zero_of_le hR_pos hz.le
          have hd0 : fderiv ℝ (chiOuter R) x = 0 := by rw [hχ0.fderiv_eq]; simp
          have hlap0 : Δ (chiOuter R) x = 0 := laplacian_eq_zero_of_eventuallyEq_const hχ0
          exact hx (by simp [hlap0, hd0])
        exact hcont.integrable_of_hasCompactSupport hcs
      simp_rw [hpt_split] at hu_int0
      rw [integral_add hint_inner hint_outer,
        integral_shell_ibp hu_in_cd hG₀_in_cd
          ((contDiff_etaInner x₀ (hε_pos n)).of_le (by norm_num))
          (hasCompactSupport_fderiv_etaInner x₀ (hε_pos n))] at hu_int0
      have hcongr_in : ∫ x : E3, ∑ i : Fin 3,
          (u_in x * fderiv ℝ G₀_in x (eb i) - G₀_in x * fderiv ℝ u_in x (eb i)) *
            fderiv ℝ (etaInner x₀ (ε n)) x (eb i) ∂volume =
          ∫ x : E3, ∑ i : Fin 3,
            (u x * fderiv ℝ G₀ x (eb i) - G₀ x * fderiv ℝ u x (eb i)) *
              fderiv ℝ (etaInner x₀ (ε n)) x (eb i) ∂volume := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        by_cases hlt : ‖x - x₀‖ < ε n
        · simp [fderiv_etaInner_eq_zero_of_lt (hε_pos n) hlt]
        · push Not at hlt
          by_cases hgt : 2 * ε n < ‖x - x₀‖
          · simp [fderiv_etaInner_eq_zero_of_gt (hε_pos n) hgt]
          · push Not at hgt
            have hopenG : IsOpen {z : E3 | ε n / 2 < ‖z - x₀‖} :=
              isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
            have hGeq : G₀_in =ᶠ[𝓝 x] G₀ :=
              Filter.Eventually.mono
                (hopenG.mem_nhds (by change ε n / 2 < ‖x - x₀‖; linarith [hε_pos n]))
                fun z (hz : ε n / 2 < ‖z - x₀‖) => by
                  have h2 : 2 * (ε n / 4) ≤ ‖z - x₀‖ := by linarith
                  dsimp only [G₀_in]
                  rw [etaInner_eq_one_of_le (by positivity : 0 < ε n / 4) h2, one_mul]
            have hopenU : IsOpen {z : E3 | d₀ / 2 < ‖z - y‖} :=
              isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
            have hgt_y : d₀ / 2 < ‖x - y‖ := by
              have htri : ‖x₀ - y‖ ≤ ‖x - x₀‖ + ‖x - y‖ := by
                calc ‖x₀ - y‖ = ‖(x - y) - (x - x₀)‖ := by abel_nf
                  _ ≤ ‖x - y‖ + ‖x - x₀‖ := norm_sub_le _ _
                  _ = ‖x - x₀‖ + ‖x - y‖ := add_comm _ _
              have : d₀ ≤ ‖x₀ - y‖ / 2 := min_le_left _ _
              linarith
            have hUeq : u_in =ᶠ[𝓝 x] u :=
              Filter.Eventually.mono (hopenU.mem_nhds hgt_y) fun z (hz : d₀ / 2 < ‖z - y‖) => by
                have h2 : 2 * (d₀ / 4) ≤ ‖z - y‖ := by linarith
                dsimp only [u_in]
                rw [etaInner_eq_one_of_le (by positivity : 0 < d₀ / 4) h2, one_mul]
            simp [hGeq.self_of_nhds, hGeq.fderiv_eq, hUeq.self_of_nhds, hUeq.fderiv_eq]
      rw [hcongr_in] at hu_int0
      exact hu_int0
    -- Take `n → ∞` using `inner_shell_limit` to get `-u x₀ + I_out = 0`, i.e., `u x₀ = I_out`
    have hu_ball : ContDiffOn ℝ 2 u (Metric.ball x₀ d₀) := by
      refine (hu_cd.of_le (by norm_num)).mono fun z hz => ?_
      intro hzy
      rw [hzy] at hz
      simp only [Metric.mem_ball, dist_eq_norm] at hz
      have : d₀ ≤ ‖x₀ - y‖ / 2 := min_le_left _ _
      rw [norm_sub_rev] at hz
      linarith
    have hlim_in := (inner_shell_limit k x₀ hd₀ hu_ball).add_const I_out
    have hzero_lim : Tendsto (fun n : ℕ =>
        (∫ x : E3, ∑ i : Fin 3,
          (u x * fderiv ℝ G₀ x (eb i) - G₀ x * fderiv ℝ u x (eb i)) *
            fderiv ℝ (etaInner x₀ (ε n)) x (eb i) ∂volume) + I_out) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun n => (hsplit_n n).symm
    have hsum0 : -u x₀ + I_out = 0 := tendsto_nhds_unique hlim_in hzero_lim
    have hu_eq_I : u x₀ = I_out := by linear_combination -hsum0
    -- Finally rewrite `I_out` via `integral_shell_ibp` and radial derivative of `chiOuter R`
    rw [hu_eq_I]
    simp only [I_out]
    rw [integral_shell_ibp hu_out_cd hG₀_out_cd
      ((contDiff_chiOuter hR_pos).of_le (by norm_num))
      (hasCompactSupport_fderiv_chiOuter hR_pos)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hlt : ‖x‖ < R
    · simp [fderiv_chiOuter_eq_zero_of_lt hR_pos hlt, wOuter_eq_zero_of_lt hR_pos hlt]
    · push Not at hlt
      have hx0 : x ≠ 0 := fun h => by subst h; simp at hlt; linarith
      have hopenG : IsOpen {z : E3 | (1 / 2 : ℝ) < ‖z - x₀‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
      have hgt_x₀ : (1 / 2 : ℝ) < ‖x - x₀‖ := by
        have : ‖x‖ - ‖x₀‖ ≤ ‖x - x₀‖ := norm_sub_norm_le x x₀
        linarith
      have hGeq : G₀_out =ᶠ[𝓝 x] G₀ :=
        Filter.Eventually.mono (hopenG.mem_nhds hgt_x₀)
          fun z (hz : (1 / 2 : ℝ) < ‖z - x₀‖) => by
            have h2 : 2 * (1 / 4 : ℝ) ≤ ‖z - x₀‖ := by linarith
            dsimp only [G₀_out]
            rw [etaInner_eq_one_of_le (by norm_num : (0 : ℝ) < 1 / 4) h2, one_mul]
      have hopenU : IsOpen {z : E3 | (1 / 2 : ℝ) < ‖z - y‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
      have hgt_y : (1 / 2 : ℝ) < ‖x - y‖ := by
        have : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
        linarith
      have hUeq : u_out =ᶠ[𝓝 x] u :=
        Filter.Eventually.mono (hopenU.mem_nhds hgt_y)
          fun z (hz : (1 / 2 : ℝ) < ‖z - y‖) => by
            have h2 : 2 * (1 / 4 : ℝ) ≤ ‖z - y‖ := by linarith
            dsimp only [u_out]
            rw [etaInner_eq_one_of_le (by norm_num : (0 : ℝ) < 1 / 4) h2, one_mul]
      have hdecomp : (‖x‖⁻¹ : ℝ) • x = ∑ i : Fin 3, (x i / ‖x‖) • eb i := by
        ext j
        simp [eb, EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, div_eq_inv_mul]
      have hterm : ∀ i : Fin 3,
          (u_out x * fderiv ℝ G₀_out x (eb i) - G₀_out x * fderiv ℝ u_out x (eb i)) *
            fderiv ℝ (chiOuter R) x (eb i) =
          ((wOuter R x : ℝ) : ℂ) *
            (G₀ x * (((x i / ‖x‖ : ℝ) : ℂ) * fderiv ℝ u x (eb i)) -
              u x * (((x i / ‖x‖ : ℝ) : ℂ) * fderiv ℝ G₀ x (eb i))) := by
        intro i
        rw [fderiv_chiOuter_apply hR_pos hx0 (eb i), real_inner_comm, inner_eb,
          hGeq.self_of_nhds, hGeq.fderiv_eq, hUeq.self_of_nhds, hUeq.fderiv_eq]
        push_cast; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsu : ∑ i : Fin 3, (((x i / ‖x‖ : ℝ) : ℂ) * fderiv ℝ u x (eb i)) =
          fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) := by
        rw [hdecomp, map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, Complex.real_smul]
      have hsG : ∑ i : Fin 3, (((x i / ‖x‖ : ℝ) : ℂ) * fderiv ℝ G₀ x (eb i)) =
          fderiv ℝ G₀ x ((‖x‖⁻¹ : ℝ) • x) := by
        rw [hdecomp, map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, Complex.real_smul]
      rw [hsu, hsG]; ring
  -- Step 2: Show `‖u x₀‖ < δ` for every `δ > 0` by taking `R` large enough
  by_contra hne0
  have hpos : 0 < ‖u x₀‖ := norm_pos_iff.mpr hne0
  -- Choose `R_som` so `‖x‖ * ‖∂_r u - I k u‖ < η_som` for `‖x‖ ≥ R_som`
  set η_som : ℝ := ‖u x₀‖ / (2 * (B * (16 / 3) + 1))
  have hη_som : 0 < η_som := by positivity
  have hev_som := eventually_atTop.mp (eventually_comap.mp (hu_som.eventually
    (Metric.ball_mem_nhds 0 hη_som)))
  obtain ⟨R_som, hR_som⟩ := hev_som
  -- Choose `R` huge enough that both `O(1/R)` terms are `< ‖u x₀‖ / 2`
  set C_amgm : ℝ := M_u / 2 + B * C_G ^ 2 * (16 / 3 * Real.pi)
  have hC_amgm : 0 ≤ C_amgm := by positivity
  let R : ℝ := max (max R₁ (2 * (‖x₀‖ + ‖y‖ + 1))) (max R_som (2 * C_amgm / ‖u x₀‖ + 1))
  have hR_ge1 : max R₁ (2 * (‖x₀‖ + ‖y‖ + 1)) ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by
    linarith [le_max_right R₁ (2 * (‖x₀‖ + ‖y‖ + 1)), norm_nonneg x₀, norm_nonneg y]
  have hR_L2 : R₁ ≤ R := (le_max_left _ _).trans hR_ge1
  have hR_som_le : R_som ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR_amgm : C_amgm / R < ‖u x₀‖ / 2 := by
    have h1 : 2 * C_amgm / ‖u x₀‖ < R := lt_of_lt_of_le (by linarith)
      ((le_max_right _ _).trans (le_max_right _ _))
    rw [div_lt_iff₀ hR_pos]
    have h2 : 2 * C_amgm < R * ‖u x₀‖ := by
      rw [div_lt_iff₀ hpos] at h1
      linarith
    linarith
  -- Bound the integral in `hrep R hR_ge1`
  have hu_eq := hrep R hR_ge1
  have hbd_int : ‖u x₀‖ ≤
      (∫ x : E3, wOuter R x * (1 / (2 * Real.pi * R)) * (η_som / R) ∂volume) +
      (1 / (2 * R)) * (∫ x : E3, wOuter R x * ‖u x‖ ^ 2 ∂volume) +
      (R / 2) * (∫ x : E3, wOuter R x * (C_G / R ^ 2) ^ 2 ∂volume) := by
    rw [hu_eq]
    have hsupp_w : HasCompactSupport (wOuter R) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R)) ?_
      intro x hx
      simp only [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      exact hx (wOuter_eq_zero_of_gt hR_pos hgt)
    have hcont_w : Continuous (wOuter R) :=
      (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
        (continuous_const.sub (continuous_norm.div_const R))).div_const R
    have hint_w : Integrable (wOuter R) volume := hcont_w.integrable_of_hasCompactSupport hsupp_w
    have hint_u2 : Integrable (fun x : E3 => wOuter R x * ‖u x‖ ^ 2) volume := by
      have hcont : Continuous (fun x : E3 => wOuter R x * ‖u x‖ ^ 2) := by
        rw [continuous_iff_continuousAt]; intro x
        by_cases hlt : ‖x‖ < R
        · have hopen : IsOpen {z : E3 | ‖z‖ < R} := isOpen_lt continuous_norm continuous_const
          have heq : (fun z => wOuter R z * ‖u z‖ ^ 2) =ᶠ[𝓝 x] 0 :=
            Filter.Eventually.mono (hopen.mem_nhds hlt) fun z hz => by
              simp [wOuter_eq_zero_of_lt hR_pos hz]
          exact continuousAt_const.congr heq.symm
        · push Not at hlt
          have hxy : x ≠ y := fun h => by
            rw [h] at hlt; linarith [le_max_right R₁ (2 * (‖x₀‖ + ‖y‖ + 1)), norm_nonneg x₀]
          exact hcont_w.continuousAt.mul
            (((hu_cd.contDiffAt (isOpen_ne.mem_nhds hxy)).continuousAt.norm).pow 2)
      exact hcont.integrable_of_hasCompactSupport hsupp_w.mul_right
    have hint_rhs : Integrable (fun x : E3 =>
        wOuter R x * (1 / (2 * Real.pi * R)) * (η_som / R) +
        (1 / (2 * R)) * (wOuter R x * ‖u x‖ ^ 2) +
        (R / 2) * (wOuter R x * (C_G / R ^ 2) ^ 2)) volume :=
      (((hint_w.mul_const _).mul_const _).add (hint_u2.const_mul _)).add
        ((hint_w.mul_const _).const_mul _)
    have hnorm_le := MeasureTheory.norm_integral_le_integral_norm (μ := volume)
      (f := fun x : E3 => ((wOuter R x : ℝ) : ℂ) *
        (G₀ x * (fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x) -
          u x * (fderiv ℝ G₀ x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * G₀ x)))
    have hpt_bd : ∀ x : E3,
        ‖((wOuter R x : ℝ) : ℂ) *
          (G₀ x * (fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x) -
            u x * (fderiv ℝ G₀ x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * G₀ x))‖ ≤
        wOuter R x * (1 / (2 * Real.pi * R)) * (η_som / R) +
        (1 / (2 * R)) * (wOuter R x * ‖u x‖ ^ 2) +
        (R / 2) * (wOuter R x * (C_G / R ^ 2) ^ 2) := by
      intro x
      by_cases hlt : ‖x‖ < R
      · simp [wOuter_eq_zero_of_lt hR_pos hlt]
      · push Not at hlt
        have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR_pos hlt
        have hw : 0 ≤ wOuter R x := wOuter_nonneg hR_pos x
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
        -- Bound `‖G₀ x‖ ≤ 1 / (2 π R)`
        have hxx₀_ge : R / 2 ≤ ‖x - x₀‖ := by
          have : ‖x‖ - ‖x₀‖ ≤ ‖x - x₀‖ := norm_sub_norm_le x x₀
          linarith [le_max_right R₁ (2 * (‖x₀‖ + ‖y‖ + 1)), norm_nonneg y]
        have hxx₀_pos : 0 < ‖x - x₀‖ := by linarith
        have hG₀_le : ‖G₀ x‖ ≤ 1 / (2 * Real.pi * R) := by
          have hexp : ‖Complex.exp (Complex.I * k * ‖x - x₀‖)‖ = 1 := by
            rw [Complex.norm_exp]; simp
          have hGn : ‖G₀ x‖ = 1 / (4 * Real.pi * ‖x - x₀‖) := by
            simp only [G₀, greenFun, norm_div, hexp, norm_mul, Complex.norm_ofNat,
              Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
              Real.norm_of_nonneg hxx₀_pos.le]
          rw [hGn]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [Real.pi_pos])
        -- Bound `‖∂_r u - I k u‖ ≤ η_som / R`
        have hsom_u : ‖fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x‖ ≤ η_som / R := by
          have h1 := hR_som ‖x‖ (le_trans hR_som_le hlt) x rfl
          rw [dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hx_pos.le] at h1
          have h2 : ‖fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x‖ ≤ η_som / ‖x‖ := by
            rw [le_div_iff₀ hx_pos, mul_comm]; exact h1.le
          exact h2.trans (div_le_div_of_nonneg_left hη_som.le hR_pos hlt)
        -- Bound `‖∂_r G₀ - I k G₀‖ ≤ C_G / R²`
        have hsom_G : ‖fderiv ℝ G₀ x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * G₀ x‖ ≤ C_G / R ^ 2 := by
          have hx_ge : 2 * ‖x₀‖ + 1 ≤ ‖x‖ := by
            linarith [le_max_right R₁ (2 * (‖x₀‖ + ‖y‖ + 1)), norm_nonneg y]
          exact (hG_som x hx_ge).trans (div_le_div_of_nonneg_left hC_G (pow_pos hR_pos 2)
            (pow_le_pow_left₀ hR_pos.le hlt 2))
        -- AM-GM: `‖u x‖ * (C_G / R²) ≤ (1 / (2 R)) * ‖u x‖² + (R / 2) * (C_G / R²)²`
        have hamgm : ‖u x‖ * ‖fderiv ℝ G₀ x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * G₀ x‖ ≤
            (1 / (2 * R)) * ‖u x‖ ^ 2 + (R / 2) * (C_G / R ^ 2) ^ 2 := by
          have h1 : ‖u x‖ * ‖fderiv ℝ G₀ x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * G₀ x‖ ≤
              ‖u x‖ * (C_G / R ^ 2) := mul_le_mul_of_nonneg_left hsom_G (norm_nonneg _)
          have hsq : 0 ≤ (‖u x‖ / Real.sqrt (2 * R) - Real.sqrt (2 * R) / 2 * (C_G / R ^ 2)) ^ 2 :=
            sq_nonneg _
          have h2 : ‖u x‖ * (C_G / R ^ 2) ≤
              (1 / (2 * R)) * ‖u x‖ ^ 2 + (R / 2) * (C_G / R ^ 2) ^ 2 := by
            have hmul : 0 ≤ (‖u x‖ - R * (C_G / R ^ 2)) ^ 2 := sq_nonneg _
            have h3 : 2 * R * (‖u x‖ * (C_G / R ^ 2)) ≤ ‖u x‖ ^ 2 + R ^ 2 * (C_G / R ^ 2) ^ 2 := by
              nlinarith
            have h4 : ‖u x‖ * (C_G / R ^ 2) ≤
                (‖u x‖ ^ 2 + R ^ 2 * (C_G / R ^ 2) ^ 2) / (2 * R) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            refine h4.trans (le_of_eq ?_)
            field_simp [hR_pos.ne']
          exact h1.trans h2
        have htri := norm_sub_le
          (G₀ x * (fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x))
          (u x * (fderiv ℝ G₀ x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * G₀ x))
        rw [norm_mul, norm_mul] at htri
        have ht1 : ‖G₀ x‖ * ‖fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x‖ ≤
            (1 / (2 * Real.pi * R)) * (η_som / R) := by gcongr
        have hcomb : ‖G₀ x * (fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x) -
            u x * (fderiv ℝ G₀ x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * G₀ x)‖ ≤
            (1 / (2 * Real.pi * R)) * (η_som / R) +
            (1 / (2 * R)) * ‖u x‖ ^ 2 + (R / 2) * (C_G / R ^ 2) ^ 2 := by linarith
        calc wOuter R x *
              ‖G₀ x * (fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x) -
                u x * (fderiv ℝ G₀ x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * G₀ x)‖
            ≤ wOuter R x * ((1 / (2 * Real.pi * R)) * (η_som / R) +
              (1 / (2 * R)) * ‖u x‖ ^ 2 + (R / 2) * (C_G / R ^ 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hcomb hw
          _ = wOuter R x * (1 / (2 * Real.pi * R)) * (η_som / R) +
              (1 / (2 * R)) * (wOuter R x * ‖u x‖ ^ 2) +
              (R / 2) * (wOuter R x * (C_G / R ^ 2) ^ 2) := by ring
    have hint_lhs_norm : Integrable (fun x : E3 =>
        ‖((wOuter R x : ℝ) : ℂ) *
          (G₀ x * (fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x) -
            u x * (fderiv ℝ G₀ x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * G₀ x))‖) volume := by
      refine Integrable.mono' hint_rhs ?_ (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_bd x)
      have hcont : Continuous (fun x : E3 =>
          ((wOuter R x : ℝ) : ℂ) *
            (G₀ x * (fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * u x) -
              u x * (fderiv ℝ G₀ x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * G₀ x))) := by
        rw [continuous_iff_continuousAt]; intro x
        by_cases hlt : ‖x‖ < R
        · have hopen : IsOpen {z : E3 | ‖z‖ < R} := isOpen_lt continuous_norm continuous_const
          have heq : (fun z => ((wOuter R z : ℝ) : ℂ) *
              (G₀ z * (fderiv ℝ u z ((‖z‖⁻¹ : ℝ) • z) - Complex.I * k * u z) -
                u z * (fderiv ℝ G₀ z ((‖z‖⁻¹ : ℝ) • z) - Complex.I * k * G₀ z))) =ᶠ[𝓝 x] 0 :=
            Filter.Eventually.mono (hopen.mem_nhds hlt) fun z hz => by
              simp [wOuter_eq_zero_of_lt hR_pos hz]
          exact continuousAt_const.congr heq.symm
        · push Not at hlt
          have hx0 : x ≠ 0 := fun h => by subst h; simp at hlt; linarith
          have hxy : x ≠ y := fun h => by
            rw [h] at hlt; linarith [le_max_right R₁ (2 * (‖x₀‖ + ‖y‖ + 1)), norm_nonneg x₀]
          have hxx₀ : x ≠ x₀ := fun h => by
            rw [h] at hlt; linarith [le_max_right R₁ (2 * (‖x₀‖ + ‖y‖ + 1)), norm_nonneg y]
          have hu_at := hu_cd.contDiffAt (isOpen_ne.mem_nhds hxy)
          have hG_at := (contDiffOn_greenFun k x₀).contDiffAt (isOpen_ne.mem_nhds hxx₀)
          have hdir : ContinuousAt (fun z : E3 => (‖z‖⁻¹ : ℝ) • z) x :=
            (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx0)).smul continuousAt_id
          have hdu := ((hu_at.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).continuousAt_fderiv
            one_ne_zero).clm_apply hdir
          have hdG := ((hG_at.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).continuousAt_fderiv
            one_ne_zero).clm_apply hdir
          exact (Complex.ofRealCLM.continuous.continuousAt.comp hcont_w.continuousAt).mul
            ((hG_at.continuousAt.mul (hdu.sub (continuousAt_const.mul hu_at.continuousAt))).sub
              (hu_at.continuousAt.mul (hdG.sub (continuousAt_const.mul hG_at.continuousAt))))
      exact hcont.norm.aestronglyMeasurable
    refine hnorm_le.trans ?_
    refine (integral_mono hint_lhs_norm hint_rhs hpt_bd).trans (le_of_eq ?_)
    have hi1 : Integrable (fun x : E3 => wOuter R x * (1 / (2 * Real.pi * R)) * (η_som / R))
        volume := (hint_w.mul_const _).mul_const _
    have hi2 : Integrable (fun x : E3 => 1 / (2 * R) * (wOuter R x * ‖u x‖ ^ 2)) volume :=
      hint_u2.const_mul _
    have hi3 : Integrable (fun x : E3 => R / 2 * (wOuter R x * (C_G / R ^ 2) ^ 2)) volume :=
      (hint_w.mul_const _).const_mul _
    rw [integral_add (f := fun x => wOuter R x * (1 / (2 * Real.pi * R)) * (η_som / R) +
        1 / (2 * R) * (wOuter R x * ‖u x‖ ^ 2)) (hi1.add hi2) hi3,
      integral_add hi1 hi2, integral_const_mul, integral_const_mul]
  -- Bound `∫ wOuter R ≤ B * (32 / 3 * π) * R²`
  have hint_w_bd : ∫ x : E3, wOuter R x ∂volume ≤ B * (32 / 3 * Real.pi) * R ^ 2 := by
    have h1 : ∫ x : E3, wOuter R x ∂volume =
        ∫ x in Metric.ball (0 : E3) (2 * R), wOuter R x ∂volume := by
      rw [← setIntegral_univ, ← integral_indicator MeasurableSet.univ,
        ← integral_indicator Metric.isOpen_ball.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ Metric.ball (0 : E3) (2 * R)
      · simp [hx]
      · simp only [Set.indicator_of_notMem hx, Set.indicator_univ]
        simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx
        by_cases hgt : 2 * R < ‖x‖
        · exact wOuter_eq_zero_of_gt hR_pos hgt
        · have heq : ‖x‖ = 2 * R := le_antisymm (not_lt.mp hgt) hx
          have hdz : deriv Real.smoothTransition (2 - ‖x‖ / R) = 0 := by
            rw [heq, show 2 - 2 * R / R = 0 by field_simp [hR_pos.ne']; ring]
            have hcont : Continuous (deriv Real.smoothTransition) :=
              (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
            have hlim0 : Tendsto (deriv Real.smoothTransition) (𝓝[<] 0)
                (𝓝 (deriv Real.smoothTransition 0)) :=
              hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hlim_z : Tendsto (deriv Real.smoothTransition) (𝓝[<] 0) (𝓝 0) :=
              tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht =>
                (deriv_smoothTransition_eq_zero_of_lt ht).symm)
            exact tendsto_nhds_unique hlim0 hlim_z
          simp [wOuter, hdz]
    rw [h1]
    have hle_norm := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Metric.ball (0 : E3) (2 * R)) (C := B / R) measure_ball_lt_top (fun x _ => by
        rw [Real.norm_of_nonneg (wOuter_nonneg hR_pos x)]
        exact div_le_div_of_nonneg_right ((le_abs_self _).trans (hB _)) hR_pos.le)
    rw [Real.norm_eq_abs] at hle_norm
    have hle := (le_abs_self _).trans hle_norm
    refine hle.trans ?_
    rw [volume_ball_fin_three_real 0 (by positivity)]
    have hrew : B / R * (4 / 3 * Real.pi * (2 * R) ^ 3) = B * (32 / 3 * Real.pi) * R ^ 2 := by
      field_simp [hR_pos.ne']; ring
    exact le_of_eq hrew
  -- Simplify the three terms in `hbd_int` to get `‖u x₀‖ < ‖u x₀‖`, contradiction!
  rw [integral_mul_const, integral_mul_const, integral_mul_const] at hbd_int
  have ht1 : (∫ x : E3, wOuter R x ∂volume) * (1 / (2 * Real.pi * R)) * (η_som / R) ≤
      B * (16 / 3) * η_som := by
    calc (∫ x : E3, wOuter R x ∂volume) * (1 / (2 * Real.pi * R)) * (η_som / R)
        ≤ (B * (32 / 3 * Real.pi) * R ^ 2) * (1 / (2 * Real.pi * R)) * (η_som / R) := by gcongr
      _ = B * (16 / 3) * η_som := by field_simp [Real.pi_pos.ne', hR_pos.ne']; ring
  have ht1_lt : B * (16 / 3) * η_som < ‖u x₀‖ / 2 := by
    simp only [η_som]
    have hden : 0 < B * (16 / 3) + 1 := by positivity
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have ht23 : (1 / (2 * R)) * (∫ x : E3, wOuter R x * ‖u x‖ ^ 2 ∂volume) +
      (R / 2) * ((∫ x : E3, wOuter R x ∂volume) * (C_G / R ^ 2) ^ 2) ≤ C_amgm / R := by
    have h2 : (1 / (2 * R)) * (∫ x : E3, wOuter R x * ‖u x‖ ^ 2 ∂volume) ≤ (M_u / 2) / R := by
      calc (1 / (2 * R)) * (∫ x : E3, wOuter R x * ‖u x‖ ^ 2 ∂volume)
          ≤ (1 / (2 * R)) * M_u := by gcongr; exact hL2 R hR_L2
        _ = (M_u / 2) / R := by ring
    have h3 : (R / 2) * ((∫ x : E3, wOuter R x ∂volume) * (C_G / R ^ 2) ^ 2) ≤
        (B * C_G ^ 2 * (16 / 3 * Real.pi)) / R := by
      calc (R / 2) * ((∫ x : E3, wOuter R x ∂volume) * (C_G / R ^ 2) ^ 2)
          ≤ (R / 2) * ((B * (32 / 3 * Real.pi) * R ^ 2) * (C_G / R ^ 2) ^ 2) := by gcongr
        _ = (B * C_G ^ 2 * (16 / 3 * Real.pi)) / R := by field_simp [hR_pos.ne']; ring
    calc (1 / (2 * R)) * (∫ x : E3, wOuter R x * ‖u x‖ ^ 2 ∂volume) +
          (R / 2) * ((∫ x : E3, wOuter R x ∂volume) * (C_G / R ^ 2) ^ 2)
        ≤ (M_u / 2) / R + (B * C_G ^ 2 * (16 / 3 * Real.pi)) / R := add_le_add h2 h3
      _ = C_amgm / R := by simp only [C_amgm]; ring
  linarith

end Helpers

/-- For wavenumber `k > 0` and source point `y ∈ ℝ³`, the outgoing free-space Green's
function `G x = exp (I * k * ‖x - y‖) / (4 * π * ‖x - y‖)` is the unique fundamental
solution of `(Δ + k ^ 2) G = -δ_y` satisfying the Sommerfeld outgoing radiation condition.

1. `G` is locally integrable, smooth on `ℝ³ \ {y}`, solves `(Δ + k ^ 2) G = 0` away from
   `y`, and satisfies `(Δ + k ^ 2) G = -δ_y` in the sense of distributions: for every
   (complex-valued) test function `φ ∈ C_c^∞(ℝ³)`,
   `∫ x, G x * (Δ φ x + k ^ 2 * φ x) = -φ y`.
2. With `r = ‖x - y‖`, `∂_r G - I * k * G = -exp (I * k * r) / (4 * π * r ^ 2)`, hence
   the three-dimensional Sommerfeld radiation condition
   `‖x‖ * (∂G/∂‖x‖ - I * k * G) → 0` as `‖x‖ → ∞`, uniformly over directions.
3. `G` is the unique such fundamental solution: any `H` smooth away from `y` satisfying
   the same distributional identity and radiation condition agrees with `G` on `ℝ³ \ {y}`.

Sources: A. Sommerfeld, *Partial Differential Equations in Physics* (Academic Press, 1949),
Section 28, pp. 188-195; D. Colton and R. Kress, *Inverse Acoustic and Electromagnetic
Scattering Theory*, 4th ed. (Springer, 2019), Chapter 2, Sections 2.1-2.2; A. D. Pierce,
*Acoustics: An Introduction to Its Physical Principles and Applications*, 3rd ed. (Springer,
2019), Chapter 4. -/
public theorem helmholtz_outgoing_greens_sommerfeld {k : ℝ} (hk : 0 < k)
    (y : EuclideanSpace ℝ (Fin 3)) :
    let G : EuclideanSpace ℝ (Fin 3) → ℂ := fun x =>
      Complex.exp (Complex.I * k * ‖x - y‖) / (4 * Real.pi * ‖x - y‖)
    LocallyIntegrable G volume ∧
    ContDiffOn ℝ ∞ G {y}ᶜ ∧
    (∀ x, x ≠ y → Δ G x + (k : ℂ) ^ 2 * G x = 0) ∧
    (∀ φ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, G x * (Δ φ x + (k : ℂ) ^ 2 * φ x) ∂volume = -φ y) ∧
    (∀ x, x ≠ y → fderiv ℝ G x ((‖x - y‖⁻¹ : ℝ) • (x - y)) - Complex.I * k * G x =
      -Complex.exp (Complex.I * k * ‖x - y‖) / (4 * Real.pi * ‖x - y‖ ^ 2)) ∧
    Tendsto (fun x : EuclideanSpace ℝ (Fin 3) =>
      (‖x‖ : ℂ) * (fderiv ℝ G x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * G x))
      (comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) (𝓝 0) ∧
    ∀ H : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiffOn ℝ ∞ H {y}ᶜ →
      (∀ φ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, H x * (Δ φ x + (k : ℂ) ^ 2 * φ x) ∂volume = -φ y) →
      Tendsto (fun x : EuclideanSpace ℝ (Fin 3) =>
        (‖x‖ : ℂ) * (fderiv ℝ H x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * k * H x))
        (comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) (𝓝 0) →
      Set.EqOn H G {y}ᶜ :=
  ⟨locallyIntegrable_greenFun k y,
   contDiffOn_greenFun k y,
   fun _ hxy => helmholtz_greenFun k hxy,
   fun φ hφ hsupp => distributional_helmholtz_greenFun k y φ hφ hsupp,
   fun _ hxy => radial_deriv_greenFun k hxy,
   sommerfeld_tendsto_greenFun hk y,
   fun _ hH_cd hH_dist hH_som => uniqueness_sommerfeld hk y hH_cd hH_dist hH_som⟩

end WantedExt.Physics
