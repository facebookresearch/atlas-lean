/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannCylinder.Time
import MathlibExt.Analysis.InnerProductSpace.CeaLemma
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Adjoint
import MathlibExt.Analysis.FunctionalAnalysis.BanachSaks
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The zero-initial Neumann heat equation

Write the state as the time primitive of its derivative. Regularize the variational equation
for that derivative in the spatial graph norm. Testing up to each time gives bounds independent
of the regularization parameter.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open MathlibExt.Analysis.PDE.NeumannCylinder
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (partialDeriv)
open MathlibExt.Analysis.InnerProductSpace.CeaLemma
open MathlibExt.Analysis.FunctionalAnalysis.BanachSaksWanted

namespace MathlibExt.Analysis.PDE.NeumannCylinder
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "SpaceTime" => EuclideanSpace ℝ (Fin 3) × ℝ
noncomputable section

variable {Ω : Set Space} {s T : ℝ} {y g L : SpaceTime → ℝ} {D : Fin 3 → SpaceTime → ℝ}

private abbrev Qm (Ω : Set Space) (T : ℝ) : Measure SpaceTime := volume.restrict (cylinder Ω T)
private abbrev H (Ω : Set Space) (T : ℝ) := Lp ℝ 2 (Qm Ω T)
private abbrev Jet (Ω : Set Space) (T : ℝ) := PiLp 2 (fun _ : Option (Fin 3) => H Ω T)

private theorem qprod : Qm Ω T = (volume.restrict Ω).prod (volume.restrict (Ioo 0 T)) :=
  (Measure.prod_restrict Ω _).symm

private def J (f : SpaceTime → ℝ) (z : SpaceTime) := ∫ r in Ioo 0 z.2, f (z.1, r)

private theorem norm_two_sq {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : MemLp f 2 μ) : lpNorm f 2 μ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, ← one_div,
    ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)

private theorem qinner {f h : SpaceTime → ℝ} {u v : H Ω T}
    (hu : ⇑u =ᵐ[Qm Ω T] f) (hv : ⇑v =ᵐ[Qm Ω T] h) :
    ⟪u, v⟫ = ∫ z in cylinder Ω T, f z * h z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, hv] with z hz hz'
  simp only [RCLike.inner_apply', starRingEnd_apply, star_trivial, hz, hz']

private theorem lift_eq {f h : SpaceTime → ℝ} (hf : AEStronglyMeasurable f (Qm Ω T))
    (hh : AEStronglyMeasurable h (Qm Ω T)) (he : ∀ᵐ x ∂volume.restrict Ω,
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), f (x, t) = h (x, t)) : f =ᵐ[Qm Ω T] h := by
  rw [qprod] at hf hh ⊢
  refine hf.ae_eq_mk.trans (EventuallyEq.trans ?_ hh.ae_eq_mk.symm)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf.measurable_mk hh.measurable_mk)).mpr
  filter_upwards [he, Measure.ae_ae_of_ae_prod hf.ae_eq_mk,
    Measure.ae_ae_of_ae_prod hh.ae_eq_mk] with x hx hf' hh'
  filter_upwards [hx, hf', hh'] with t ht ha hb
  exact ha.symm.trans (ht.trans hb)

private theorem primitive_mem (hT : 0 < T) (hf : MemLp g 2 (Qm Ω T)) :
    MemLp (J g) 2 (Qm Ω T) ∧ lpNorm (J g) 2 (Qm Ω T) ≤ T * lpNorm g 2 (Qm Ω T) := by
  let μ := volume.restrict Ω
  let ν := volume.restrict (Ioo 0 T)
  rw [qprod] at hf ⊢
  let B := hf.aestronglyMeasurable.mk g
  have hB : Measurable B := hf.aestronglyMeasurable.measurable_mk
  let j := fun z : SpaceTime => ∫ r, (Ioo 0 z.2).indicator (fun v => B (z.1, v)) r ∂ν
  have hm : Measurable j := by
    let f := fun z : SpaceTime × ℝ => (Ioo 0 z.1.2).indicator (fun v => B (z.1.1, v)) z.2
    have h : Measurable f := by
      have hs : MeasurableSet {z : SpaceTime × ℝ | 0 < z.2 ∧ z.2 < z.1.2} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst.snd)
      exact (hB.comp (measurable_fst.fst.prodMk measurable_snd)).indicator hs
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hp : ∀ᵐ z ∂μ.prod ν, z.2 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  have hj : AEStronglyMeasurable (J g) (μ.prod ν) := by
    apply hm.aestronglyMeasurable.congr
    filter_upwards [hp, Measure.quasiMeasurePreserving_fst.ae
      (Measure.ae_ae_of_ae_prod hf.aestronglyMeasurable.ae_eq_mk)] with z hz hx
    unfold j ν
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hz.2.le)]
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hz.2.le) le_rfl) hx]
      with r hr using hr.symm
  let A := fun x => ∫ t in Ioo 0 T, g (x, t) ^ 2
  have hi : Integrable A μ := hf.integrable_sq.integral_prod_left
  have hle : ∀ᵐ z ∂μ.prod ν, J g z ^ 2 ≤ T * A z.1 := by
    filter_upwards [hp, Measure.quasiMeasurePreserving_fst.ae hf.integrable_sq.prod_right_ae,
      Measure.quasiMeasurePreserving_fst.ae hf.aestronglyMeasurable.prodMk_left] with z hz hs hsm
    let f := fun t => g (z.1, t)
    have hft : MemLp f 2 ν := (memLp_two_iff_integrable_sq hsm).mpr hs
    have hr : volume.restrict (Ioo 0 z.2) ≤ ν :=
      Measure.restrict_mono (Ioo_subset_Ioo_right hz.2.le) le_rfl
    have hu := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (μ := volume.restrict (Ioo 0 z.2)) (f := fun _ => (1 : ℝ)) (g := f) (memLp_const 1)
      (by norm_num; exact hft.mono_measure hr)
    simp only [norm_one, one_mul, one_pow, integral_const, smul_eq_mul, mul_one,
      Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow,
      measureReal_restrict_apply_univ, Real.volume_real_Ioo, sub_zero, max_eq_left hz.1.le] at hu
    have hsq := pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm f).trans hu) 2
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hz.1.le,
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
    exact hsq.trans (mul_le_mul hz.2.le (integral_mono_measure hr
      (.of_forall fun _ => sq_nonneg _) hft.integrable_sq) (integral_nonneg fun _ => sq_nonneg _)
      hT.le)
  have hmaj : Integrable (fun z : SpaceTime => T * A z.1) (μ.prod ν) := (hi.comp_fst ν).const_mul T
  have hsq : Integrable (fun z => J g z ^ 2) (μ.prod ν) := by
    apply hmaj.mono' (hj.pow 2)
    filter_upwards [hle] with z hz
    rwa [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
  have hj₂ := (memLp_two_iff_integrable_sq hj).mpr hsq
  refine ⟨hj₂, le_of_sq_le_sq ?_ (mul_nonneg hT.le lpNorm_nonneg)⟩
  rw [norm_two_sq hj₂, mul_pow, norm_two_sq hf]
  refine (integral_mono_ae hsq hmaj hle).trans_eq ?_
  rw [integral_prod _ hmaj, integral_prod _ hf.integrable_sq]
  simp only [μ, ν, integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioo, sub_zero,
    max_eq_left hT.le, smul_eq_mul, integral_const_mul, A, sq, mul_assoc]

private theorem primitive_add (hf : MemLp g 2 (Qm Ω T)) (hy : MemLp y 2 (Qm Ω T)) :
    J (g + y) =ᵐ[Qm Ω T] J g + J y := by
  rw [qprod] at hf hy ⊢
  have hs {f : SpaceTime → ℝ} (h : MemLp f 2
      ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T)))) :
      ∀ᵐ x ∂volume.restrict Ω, IntegrableOn (fun r => f (x, r)) (Ioo 0 T) := by
    filter_upwards [h.aestronglyMeasurable.prodMk_left, h.integrable_sq.prod_right_ae] with x hx hi
    exact ((memLp_two_iff_integrable_sq hx).mpr hi).integrable (by norm_num)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hs hf),
    Measure.quasiMeasurePreserving_fst.ae (hs hy),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)] with z hg hy' hz
  exact integral_add (hg.mono_set (Ioo_subset_Ioo_right hz.2.le))
    (hy'.mono_set (Ioo_subset_Ioo_right hz.2.le))

private theorem primitive_congr (h : g =ᵐ[Qm Ω T] y) : J g =ᵐ[Qm Ω T] J y := by
  rw [qprod] at h ⊢
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod h),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)] with z he hz
  exact integral_congr_ae (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hz.2.le) le_rfl) he)

private theorem primitive_operator (Ω : Set Space) (hT : 0 < T) :
    ∃ K : H Ω T →L[ℝ] H Ω T, ∀ u, ⇑(K u) =ᵐ[Qm Ω T] J u := by
  let K (u : H Ω T) := (primitive_mem hT (Lp.memLp u)).1.toLp (J u)
  have he (u : H Ω T) : ⇑(K u) =ᵐ[Qm Ω T] J u :=
    (primitive_mem hT (Lp.memLp u)).1.coeFn_toLp
  let A : H Ω T →ₗ[ℝ] H Ω T := {
    toFun := K
    map_add' := by
      intro u v
      apply Lp.ext
      refine (he _).trans ((primitive_congr (Lp.coeFn_add u v)).trans ?_)
      refine (primitive_add (Lp.memLp u) (Lp.memLp v)).trans ?_
      exact ((he u).add (he v)).symm.trans (Lp.coeFn_add _ _).symm
    map_smul' := by
      intro c u
      apply Lp.ext
      refine (he _).trans ((primitive_congr (Lp.coeFn_smul c u)).trans ?_)
      filter_upwards [he u, Lp.coeFn_smul c (K u)] with z hz he'
      simp only [RingHom.id_apply, he', Pi.smul_apply, hz, J, smul_eq_mul, integral_const_mul] }
  refine ⟨A.mkContinuous T ?_, he⟩
  intro u
  change ‖K u‖ ≤ T * ‖u‖
  unfold K
  rw [Lp.norm_toLp, Lp.norm_def, toReal_eLpNorm, toReal_eLpNorm]
  exact (primitive_mem hT (Lp.memLp u)).2

private theorem primitive_energy (hf : MemLp g 2 (Qm Ω T)) (hs : 0 < s) (hsT : s ≤ T) :
    (∫ z in cylinder Ω s, J g z * g z) = (∫ x in Ω, J g (x, s) ^ 2) / 2 := by
  have hgs : MemLp g 2 (Qm Ω s) := hf.mono_measure
    (Measure.restrict_mono (prod_mono Subset.rfl (Ioo_subset_Ioo_right hsT)) le_rfl)
  have hi : Integrable (fun z => J g z * g z) (Qm Ω s) :=
    (primitive_mem hs hgs).1.integrable_mul hgs
  rw [qprod] at hi hgs
  change (∫ z, J g z * g z ∂Qm Ω s) = _
  rw [qprod, integral_prod _ hi, ← integral_div]
  apply integral_congr_ae
  filter_upwards [hgs.aestronglyMeasurable.prodMk_left, hgs.integrable_sq.prod_right_ae]
    with x hx hgi
  let u := fun t => ∫ r in (0 : ℝ)..t, g (x, r)
  have ht : IntervalIntegrable (fun t => g (x, t)) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).mpr
      (((memLp_two_iff_integrable_sq hx).mpr hgi).integrable (by norm_num))
  have hu : AbsolutelyContinuousOnInterval u 0 s :=
    ht.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have he (t : ℝ) (ht : 0 ≤ t) : J g (x, t) = u t := by
    simp only [J, u, intervalIntegral.integral_of_le ht, restrict_Ioo_eq_restrict_Ioc]
  have h : (∫ r in (0 : ℝ)..s, J g (x, r) * g (x, r)) =
      ∫ r in (0 : ℝ)..s, deriv (fun t => u t * u t) r / 2 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ht.ae_hasDerivAt_integral] with t h hmem
    have hd : HasDerivAt u (g (x, t)) t := h (uIoc_subset_uIcc hmem) 0 (by simp)
    rw [uIoc_of_le hs.le] at hmem
    rw [he t hmem.1.le, (hd.fun_mul hd).deriv]
    ring
  rw [intervalIntegral.integral_of_le hs.le, ← restrict_Ioo_eq_restrict_Ioc,
    intervalIntegral.integral_div, (hu.fun_mul hu).integral_deriv_eq_sub] at h
  rw [he s hs.le, h, show u 0 = 0 by simp [u], mul_zero, sub_zero, sq]

private theorem time_of_primitive (hT : 0 < T) (hy : MemLp y 2 (Qm Ω T))
    (hg : MemLp g 2 (Qm Ω T)) (he : y =ᵐ[Qm Ω T] J g) : HasWeakTimeDerivInitial Ω T y g 0 := by
  refine ⟨hy, hg, MemLp.zero, ?_⟩
  intro ψ hψ
  let d := fun z => fderiv ℝ ψ z (0, 1)
  have hd : MemLp d 2 (Qm Ω T) :=
    ((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hψ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ _))
  have hp : MemLp ψ 2 (Qm Ω T) := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
  have h1 : Integrable (fun z => y z * d z) (Qm Ω T) := hy.integrable_mul hd
  have h2 : Integrable (fun z => g z * ψ z) (Qm Ω T) := hg.integrable_mul hp
  simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero]
  change (∫ z, y z * d z ∂Qm Ω T) + ∫ z, g z * ψ z ∂Qm Ω T = 0
  rw [← integral_add h1 h2]
  have hi : Integrable (fun z => y z * d z + g z * ψ z) (Qm Ω T) := h1.add h2
  rw [qprod] at hi hg he ⊢
  rw [integral_prod _ hi]
  suffices hh : ∀ᵐ x ∂volume.restrict Ω, (∫ t in Ioo 0 T,
      y (x, t) * d (x, t) + g (x, t) * ψ (x, t)) = 0 from
    (integral_congr_ae hh).trans (integral_zero _ _)
  filter_upwards [Measure.ae_ae_of_ae_prod he, hg.aestronglyMeasurable.prodMk_left,
    hg.integrable_sq.prod_right_ae] with x hx h₁ h₂
  let v := fun t => ∫ r in (0 : ℝ)..t, g (x, r)
  let w := fun t => ψ (x, t)
  have hgi : IntervalIntegrable (fun t => g (x, t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
      (((memLp_two_iff_integrable_sq h₁).mpr h₂).integrable (by norm_num))
  have hv : AbsolutelyContinuousOnInterval v 0 T :=
    hgi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hw : AbsolutelyContinuousOnInterval w 0 T :=
    ((hψ.1.comp (contDiff_const.prodMk contDiff_id)).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  have hder (t) : deriv w t = d (x, t) := by
    have ha : HasDerivAt (fun t : ℝ => (x, t)) ((0 : Space), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
    exact ((hψ.1.differentiable (by simp) (x, t)).hasFDerivAt.comp_hasDerivAt t ha).deriv
  have hzero : w T = 0 := by
    change ψ (x, T) = 0
    exact image_eq_zero_of_notMem_tsupport (show (x, T) ∉ tsupport ψ from
      fun h => lt_irrefl _ (hψ.2.2 h).2)
  have h := hv.integral_deriv_mul_eq_sub hw
  rw [hzero, show v 0 = 0 by simp [v], mul_zero, zero_mul, sub_zero,
    intervalIntegral.integral_of_le hT.le, ← restrict_Ioo_eq_restrict_Ioc] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards [hx, ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae hgi.ae_hasDerivAt_integral] with t hyt ht hg'
  have hvt : J g (x, t) = v t := by
    simp only [J, v, intervalIntegral.integral_of_le ht.1.le, restrict_Ioo_eq_restrict_Ioc]
  have hm : t ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self ht
  rw [hyt, hvt, hder, show deriv v t = g (x, t) from (hg' hm 0 (by simp)).deriv, add_comm]

private theorem primitive_unique_ae (hb : Bornology.IsBounded Ω) (hT : 0 < T)
    (ht : HasWeakTimeDerivInitial Ω T y g 0) : y =ᵐ[Qm Ω T] J g := by
  apply lift_eq ht.1.aestronglyMeasurable (primitive_mem hT ht.2.1).1.aestronglyMeasurable
  filter_upwards [initial_primitive hb hT ht] with x hx
  filter_upwards [hx, ae_restrict_mem measurableSet_Ioo] with t h ht'
  rwa [J, restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le ht'.1.le]

/-- On a bounded tissue domain with `T > 0`, the time derivative transfers with a minus sign
from a weakly differentiable field with zero initial trace to one with zero terminal trace. -/
public theorem time_pair (hb : Bornology.IsBounded Ω) (hT : 0 < T)
    (hy : HasWeakTimeDerivInitial Ω T y g 0) {p q : SpaceTime → ℝ}
    (hp : HasWeakTimeDerivTerminal Ω T p q 0) :
    (∫ z in cylinder Ω T, g z * p z) = -∫ z in cylinder Ω T, y z * q z := by
  have h1 : Integrable (fun z => g z * p z) (Qm Ω T) := hy.2.1.integrable_mul hp.1
  have h2 : Integrable (fun z => y z * q z) (Qm Ω T) := hy.1.integrable_mul hp.2.1
  have hs {f : SpaceTime → ℝ} (hf : MemLp f 2 (Qm Ω T)) :
      ∀ᵐ x ∂volume.restrict Ω, IntervalIntegrable (fun t => f (x, t)) volume 0 T := by
    rw [qprod] at hf
    filter_upwards [hf.aestronglyMeasurable.prodMk_left, hf.integrable_sq.prod_right_ae]
      with x h h'
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
      (((memLp_two_iff_integrable_sq h).mpr h').integrable (by norm_num))
  rw [← add_eq_zero_iff_eq_neg]
  change (∫ z, g z * p z ∂Qm Ω T) + ∫ z, y z * q z ∂Qm Ω T = 0
  rw [← integral_add h1 h2]
  have hi : Integrable (fun z => g z * p z + y z * q z) (Qm Ω T) := h1.add h2
  rw [qprod] at hi ⊢
  rw [integral_prod _ hi]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [hs hy.2.1, hs hp.2.1, initial_primitive hb hT hy, terminal_primitive hb hT hp]
    with x hg hq hxy hxp
  let u := fun t => ∫ r in (0 : ℝ)..t, g (x, r)
  let v := fun t => ∫ r in T..t, q (x, r)
  have hu : AbsolutelyContinuousOnInterval u 0 T :=
    hg.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hv : AbsolutelyContinuousOnInterval v 0 T :=
    hq.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have he := hu.integral_deriv_mul_eq_sub hv
  rw [show v T = 0 by simp [v], show u 0 = 0 by simp [u], zero_mul, mul_zero, sub_zero,
    intervalIntegral.integral_of_le hT.le, ← restrict_Ioo_eq_restrict_Ioc] at he
  refine (integral_congr_ae ?_).trans he
  filter_upwards [hxy, hxp, ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae hg.ae_hasDerivAt_integral, ae_restrict_of_ae hq.ae_hasDerivAt_integral]
    with t hyt hpt ht hg' hq'
  have hm : t ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self ht
  simp only [hyt, hpt, show deriv u t = g (x, t) from (hg' hm 0 (by simp)).deriv,
    show deriv v t = q (x, t) from (hq' hm T (by simp)).deriv, u, v]

private theorem spatial_of_slices (hy : MemLp y 2 (Qm Ω T)) (hd : ∀ i, MemLp (D i) 2 (Qm Ω T))
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ i,
      IsWeakPartialDerivOn Ω i (fun x => y (x, t)) (fun x => D i (x, t))) :
    HasWeakSpatialPartials Ω T y D := by
  refine ⟨hy, hd, ?_⟩
  intro φ hφ i
  let e : Space := EuclideanSpace.single i 1
  let d := fun z => fderiv ℝ φ z (e, 0)
  have hφ₂ : MemLp φ 2 (Qm Ω T) := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hd₂ : MemLp d 2 (Qm Ω T) :=
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ _))
  have hi : Integrable (fun z => y z * d z) (Qm Ω T) := hy.integrable_mul hd₂
  have hi' : Integrable (fun z => D i z * φ z) (Qm Ω T) := (hd i).integrable_mul hφ₂
  change (∫ z, y z * d z ∂Qm Ω T) = -∫ z, D i z * φ z ∂Qm Ω T
  rw [qprod] at hi hi' ⊢
  rw [integral_prod_symm _ hi, integral_prod_symm _ hi', ← integral_neg]
  apply integral_congr_ae
  filter_upwards [h] with t ht
  let ψ := fun x => φ (x, t)
  have hs : tsupport ψ ⊆ Prod.fst '' tsupport φ := by
    refine closure_minimal ?_ (hφ.2.1.isCompact.image continuous_fst).isClosed
    exact fun x hx => ⟨(x, t), subset_tsupport _ hx, rfl⟩
  have hp : IsTestFunctionOn Ω ψ := ⟨hφ.1.comp (contDiff_id.prodMk contDiff_const),
    (hφ.2.1.isCompact.image continuous_fst).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (image_subset_iff.mpr fun _ hz => (hφ.2.2 hz).1)⟩
  have he (x) : partialDeriv i ψ x = d (x, t) := by
    have hcomp := ((hφ.1.differentiable (by simp) (x, t)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x))).fderiv
    change fderiv ℝ (φ ∘ fun x => (x, t)) x e = _
    simp only [id_eq] at hcomp
    rw [hcomp]
    rfl
  have hh := ht i ψ hp
  simp_rw [he] at hh
  exact hh

private theorem primitive_spatial (hT : 0 < T) (hy : HasWeakSpatialPartials Ω T y D) :
    HasWeakSpatialPartials Ω T (J y) (fun i => J (D i)) := by
  have hD := hy.2.1
  apply spatial_of_slices (primitive_mem hT hy.1).1 (fun i => (primitive_mem hT (hD i)).1)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht i φ hφ
  have htest {f : SpaceTime → ℝ} (hf : MemLp f 2 (Qm Ω T))
      {ψ : Space → ℝ} (hp : MemLp ψ 2 (volume.restrict Ω)) :
      (∫ x in Ω, J f (x, t) * ψ x) = ∫ r in Ioo 0 t, ∫ x in Ω, f (x, r) * ψ x := by
    have hr : MemLp f 2 ((volume.restrict Ω).prod (volume.restrict (Ioo 0 t))) := by
      rw [Measure.prod_restrict]
      exact hf.mono_measure (Measure.restrict_mono (prod_mono Subset.rfl
        (Ioo_subset_Ioo_right ht.2.le)) le_rfl)
    have hi : Integrable (fun z : SpaceTime => f z * ψ z.1)
        ((volume.restrict Ω).prod (volume.restrict (Ioo 0 t))) := hr.integrable_mul (hp.comp_fst _)
    exact (integral_congr_ae (.of_forall fun x => (integral_mul_const (ψ x)
      (fun r => f (x, r))).symm)).trans (integral_integral_swap
        (f := fun x r => f (x, r) * ψ x) hi)
  have hp : MemLp φ 2 (volume.restrict Ω) := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hd : MemLp (partialDeriv i φ) 2 (volume.restrict Ω) :=
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ _))
  rw [htest hy.1 hd, htest (hD i) hp, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl)
    (spatial_slices hy)] with r hr
  exact (hr.2 i).2 φ hφ

private theorem cut_spatial (hy : HasWeakSpatialPartials Ω T y D) {U : Set ℝ}
    (hu : MeasurableSet U) : HasWeakSpatialPartials Ω T ((Prod.snd ⁻¹' U).indicator y)
      (fun i => (Prod.snd ⁻¹' U).indicator (D i)) := by
  have hm : NullMeasurableSet (Prod.snd ⁻¹' U) (Qm Ω T) :=
    (hu.preimage measurable_snd).nullMeasurableSet
  apply spatial_of_slices (hy.1.indicator hm) (fun i => (hy.2.1 i).indicator hm)
  filter_upwards [spatial_slices hy] with t ht i φ hφ
  by_cases h : t ∈ U
  · simpa [h] using (ht.2 i).2 φ hφ
  · simp [h]

private theorem spatial_test {φ : SpaceTime → ℝ} (hφ : IsSpaceTimeTestFunction univ φ) :
    HasWeakSpatialPartials Ω T φ
      (fun i z => fderiv ℝ φ z (EuclideanSpace.single i 1, 0)) := by
  have hd (i : Fin 3) : MemLp (fun z => fderiv ℝ φ z (EuclideanSpace.single i 1, 0))
      2 (Qm Ω T) :=
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ _))
  apply spatial_of_slices (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1) hd
  filter_upwards with t i ψ hψ
  let v := fun x => φ (x, t)
  let e : Space := EuclideanSpace.single i 1
  have hc : ContDiff ℝ ∞ v := hφ.1.comp (contDiff_id.prodMk contDiff_const)
  have h1 : Continuous (fun x => fderiv ℝ v x e) :=
    (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : Continuous (fun x => fderiv ℝ ψ x e) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hps : HasCompactSupport (fun x => fderiv ℝ ψ x e) :=
    hψ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ _)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := v) (g := ψ) (v := e)
    ((h1.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    ((hc.continuous.mul h2).integrable_of_hasCompactSupport hps.mul_left)
    ((hc.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    (fun x _ => hc.differentiable (by simp) x) (fun x _ => hψ.1.differentiable (by simp) x)
  have he (x) : fderiv ℝ v x e = fderiv ℝ φ (x, t) (e,0) := by
    have hcomp := ((hφ.1.differentiable (by simp) (x, t)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x))).fderiv
    change fderiv ℝ (φ ∘ fun x => (x, t)) x e = _
    simp only [id_eq] at hcomp
    rw [hcomp]
    rfl
  simp_rw [he] at h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [partialDeriv, fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport ψ from
        fun h => hx (hψ.2.2 h))]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport ψ from fun h => hx (hψ.2.2 h)),
        mul_zero])]
  exact h

private theorem spatial_congr {w : SpaceTime → ℝ} {dw : Fin 3 → SpaceTime → ℝ}
    (hy : HasWeakSpatialPartials Ω T y D) (he : y =ᵐ[Qm Ω T] w)
    (hd : ∀ i, D i =ᵐ[Qm Ω T] dw i) : HasWeakSpatialPartials Ω T w dw := by
  refine ⟨hy.1.ae_eq he, fun i => (hy.2.1 i).ae_eq (hd i), ?_⟩
  intro ψ hψ i
  refine Eq.trans (integral_congr_ae ?_) ((hy.2.2 ψ hψ i).trans (congrArg Neg.neg
    (integral_congr_ae ?_)))
  · filter_upwards [he] with z hz; rw [hz]
  · filter_upwards [hd i] with z hz; rw [hz]

private theorem spatial_graph (Ω : Set Space) (T : ℝ) :
    ∃ V : Submodule ℝ (Jet Ω T), IsClosed (V : Set (Jet Ω T)) ∧ ∀ u : Jet Ω T,
      u ∈ V ↔ HasWeakSpatialPartials Ω T (u none) (fun i => u (some i)) := by
  let I := {φ : SpaceTime → ℝ // IsSpaceTimeTestFunction (cylinder Ω T) φ}
  let d := fun (φ : I) (i : Fin 3) z => fderiv ℝ φ.val z (EuclideanSpace.single i 1, 0)
  have hφ (φ : I) : MemLp φ.val 2 (Qm Ω T) :=
    φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2.1
  have hd (φ : I) (i) : MemLp (d φ i) 2 (Qm Ω T) :=
    ((φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
      ).memLp_of_hasCompactSupport (φ.property.2.1.isCompact.of_isClosed_subset
        (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ _))
  let π (i : Option (Fin 3)) : Jet Ω T →L[ℝ] H Ω T := PiLp.proj 2 _ i
  let F (φ : I) (i : Fin 3) : Jet Ω T →L[ℝ] ℝ :=
    (innerSL ℝ ((hd φ i).toLp _)).comp (π none) + (innerSL ℝ ((hφ φ).toLp _)).comp (π (some i))
  refine ⟨⨅ φ, ⨅ i, (F φ i).ker, ?_, ?_⟩
  · simp only [Submodule.coe_iInf]
    exact isClosed_iInter fun φ => isClosed_iInter fun i => (F φ i).isClosed_ker
  intro u
  have he (φ : I) (i) : F φ i u = (∫ z in cylinder Ω T, u none z * d φ i z) +
      ∫ z in cylinder Ω T, u (some i) z * φ.val z := by
    change ⟪(hd φ i).toLp _, u none⟫ + ⟪(hφ φ).toLp _, u (some i)⟫ = _
    rw [real_inner_comm, real_inner_comm (u (some i)) _,
      qinner EventuallyEq.rfl (hd φ i).coeFn_toLp, qinner EventuallyEq.rfl (hφ φ).coeFn_toLp]
  simp only [Submodule.mem_iInf]
  constructor
  · intro h
    refine ⟨Lp.memLp _, fun i => Lp.memLp _, ?_⟩
    intro φ hp i
    have hh : F ⟨φ, hp⟩ i u = 0 := h ⟨φ, hp⟩ i
    rw [he] at hh
    exact add_eq_zero_iff_eq_neg.mp hh
  · intro h φ i
    change F φ i u = 0
    rw [he, add_eq_zero_iff_eq_neg]
    exact h.2.2 φ.val φ.property i

private def jetEnergy (y : Jet Ω T) (t : ℝ) : ℝ :=
  ∑ i, ∫ x in Ω, y i (x, t) ^ 2

private def restrictTime (U : Set ℝ) (hu : MeasurableSet U) (v : H Ω T) : H Ω T :=
  ((Lp.memLp v).indicator (hu.preimage measurable_snd).nullMeasurableSet).toLp _

private theorem inner_cut {U : Set ℝ} (hu : MeasurableSet U) (v w : H Ω T) :
    ⟪v, restrictTime U hu w⟫ = ∫ t in U, (∫ x in Ω, v (x, t) * w (x, t))
      ∂volume.restrict (Ioo 0 T) := by
  let A : Set SpaceTime := Prod.snd ⁻¹' U
  have hA : MeasurableSet A := hu.preimage measurable_snd
  have he : ⇑(restrictTime U hu w) =ᵐ[Qm Ω T] A.indicator w :=
    ((Lp.memLp w).indicator hA.nullMeasurableSet).coeFn_toLp
  have hi : Integrable (fun z => v z * w z) (Qm Ω T) := (Lp.memLp v).integrable_mul (Lp.memLp w)
  rw [qinner EventuallyEq.rfl he]
  have hid : (fun z => v z * A.indicator w z) = A.indicator (fun z => v z * w z) := by
    funext z; exact (indicator_mul_right A v w).symm
  rw [hid, setIntegral_indicator hA, Measure.restrict_restrict hu]
  have hq : cylinder Ω T ∩ A = Ω ×ˢ (U ∩ Ioo 0 T) := by
    ext z
    simp only [A, cylinder, mem_inter_iff, mem_prod, mem_preimage]
    tauto
  have hres : Integrable (fun z => v z * w z)
      ((volume.restrict Ω).prod (volume.restrict (U ∩ Ioo 0 T))) := by
    rw [Measure.prod_restrict, ← hq]
    exact hi.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hx := integral_prod_symm _ hres
  rw [Measure.prod_restrict] at hx
  rw [hq]
  exact hx

private theorem jetEnergy_integral (y : Jet Ω T) {U : Set ℝ} (hu : MeasurableSet U) :
    IntegrableOn (jetEnergy y) (Ioo 0 T) ∧
      (∫ t in U, jetEnergy y t ∂volume.restrict (Ioo 0 T)) =
        ∑ i, ⟪y i, restrictTime U hu (y i)⟫ := by
  have hi (i) : IntegrableOn (fun t => ∫ x in Ω, y i (x, t) ^ 2) (Ioo 0 T) := by
    have h : Integrable (fun z => y i z ^ 2)
        ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))) := by
      rw [Measure.prod_restrict]; exact (Lp.memLp (y i)).integrable_sq
    exact h.integral_prod_right
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  unfold jetEnergy
  rw [integral_finsetSum _ (fun i _ => Integrable.restrict (s := U) (hi i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_cut]
  simp only [sq]

private theorem jetEnergy_bound (hT : 0 < T) (y : Jet Ω T) {M : ℝ}
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 T), jetEnergy y t ≤ M) : ‖y‖ ≤ Real.sqrt (T * M) := by
  obtain ⟨hi, he⟩ := jetEnergy_integral y MeasurableSet.univ
  rw [Measure.restrict_univ] at he
  have hcut (v : H Ω T) : restrictTime univ MeasurableSet.univ v = v := by
    apply Lp.ext
    have hm : MeasurableSet (Prod.snd ⁻¹' (univ : Set ℝ) : Set SpaceTime) :=
      MeasurableSet.univ.preimage measurable_snd
    exact ((Lp.memLp v).indicator hm.nullMeasurableSet).coeFn_toLp.trans
      (.of_forall fun z => indicator_of_mem (mem_univ _) _)
  simp_rw [hcut, real_inner_self_eq_norm_sq] at he
  apply Real.le_sqrt_of_sq_le
  rw [PiLp.norm_sq_eq_of_L2, ← he]
  refine (integral_mono_ae hi (integrable_const M) h).trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left hT.le, smul_eq_mul]

private theorem jetEnergy_limit {V : Submodule ℝ (Jet Ω T)} {y : ℕ → V} {u : V} {M : ℝ}
    (hy : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo 0 T), jetEnergy (y n).val t ≤ M)
    (hw : ∀ f : StrongDual ℝ V, Tendsto (fun n => f (y n)) atTop (𝓝 (f u))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), jetEnergy u.val t ≤ M := by
  let ν := volume.restrict (Ioo 0 T)
  apply ae_le_of_forall_setIntegral_le (jetEnergy_integral u.val MeasurableSet.univ).1
    (integrable_const M)
  intro U hu _
  let P (i : Option (Fin 3)) : V →L[ℝ] H Ω T := (PiLp.proj 2 _ i).comp V.subtypeL
  let R := restrictTime (Ω := Ω) (T := T) U hu
  have he (v w : H Ω T) : ⟪v, R w⟫ = ⟪R v, R w⟫ := by
    let A : Set SpaceTime := Prod.snd ⁻¹' U
    have hA : MeasurableSet A := hu.preimage measurable_snd
    have hr (z : H Ω T) : ⇑(R z) =ᵐ[Qm Ω T] A.indicator z :=
      ((Lp.memLp z).indicator hA.nullMeasurableSet).coeFn_toLp
    rw [qinner (u := v) EventuallyEq.rfl (hr w), qinner (hr v) (hr w)]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ A <;> simp [hz]
  have hlim (i) : Tendsto (fun n => ⟪(y n).val i, R (u.val i)⟫) atTop
      (𝓝 ⟪u.val i, R (u.val i)⟫) := by
    simp_rw [real_inner_comm (R (u.val i))]
    exact hw ((innerSL ℝ (R (u.val i))).comp (P i))
  have hl := tendsto_finsetSum Finset.univ fun i _ => hlim i
  unfold R at hl
  rw [← (jetEnergy_integral u.val hu).2] at hl
  have hle (n) (i) : 2 * ⟪(y n).val i, R (u.val i)⟫ ≤
      ⟪(y n).val i, R ((y n).val i)⟫ + ⟪u.val i, R (u.val i)⟫ := by
    rw [he ((y n).val i) (u.val i), he ((y n).val i) ((y n).val i), he (u.val i) (u.val i),
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    nlinarith [real_inner_le_norm (R ((y n).val i)) (R (u.val i)),
      sq_nonneg (‖R ((y n).val i)‖ - ‖R (u.val i)‖)]
  have hb : 2 * (∫ t in U, jetEnergy u.val t ∂ν) ≤
      (∫ _ in U, M ∂ν) + ∫ t in U, jetEnergy u.val t ∂ν := by
    apply le_of_tendsto (hl.const_mul 2)
    filter_upwards with n
    simp only [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun i _ => hle n i)).trans ?_
    unfold R
    rw [Finset.sum_add_distrib, ← (jetEnergy_integral (y n).val hu).2,
      ← (jetEnergy_integral u.val hu).2]
    exact add_le_add_left (integral_mono_ae
      (Integrable.restrict (s := U) (jetEnergy_integral (y n).val hu).1)
      (integrable_const _) (ae_restrict_of_ae (hy n))) _
  unfold ν at hb
  linarith

private theorem heat_approx {V : Submodule ℝ (Jet Ω T)} [CompleteSpace V]
    {K : H Ω T →L[ℝ] H Ω T} (hK : ∀ u, ⇑(K u) =ᵐ[Qm Ω T] J u)
    (hT : 0 < T) {c b ε : ℝ} (hc : 0 < c) (hb : 1 ≤ b) (hε : 0 < ε) (f : H Ω T) :
    ∃ w : V, ∀ z : V,
      c * ⟪w.val none, z.val none⟫ + b * ⟪K (w.val none), z.val none⟫ +
        (∑ i : Fin 3, ⟪K (w.val (some i)), z.val (some i)⟫) + ε * ⟪w, z⟫ = ⟪f, z.val none⟫ := by
  let P (i : Option (Fin 3)) : V →L[ℝ] H Ω T := (PiLp.proj 2 _ i).comp V.subtypeL
  let A (i) := (innerSL ℝ (E := H Ω T)).bilinearComp (K.comp (P i)) (P i)
  let B : V →L[ℝ] V →L[ℝ] ℝ :=
    c • (innerSL ℝ (E := H Ω T)).bilinearComp (P none) (P none) + b • A none +
      (∑ i : Fin 3, A (some i)) + ε • innerSL ℝ
  have hpos (u : H Ω T) : 0 ≤ ⟪K u, u⟫ := by
    rw [qinner (hK u) (v := u) EventuallyEq.rfl, primitive_energy (Lp.memLp u) hT le_rfl]
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_two
  have hB (w z : V) : B w z = c * ⟪w.val none, z.val none⟫ +
      b * ⟪K (w.val none), z.val none⟫ + (∑ i : Fin 3, ⟪K (w.val (some i)), z.val (some i)⟫) +
        ε * ⟪w, z⟫ := by
    simp only [B, add_apply, smul_apply, sum_apply, smul_eq_mul]
    rfl
  have hco : IsCoercive B := by
    refine ⟨ε, hε, fun w => ?_⟩
    rw [hB, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_assoc, ← sq]
    exact le_add_of_nonneg_left (add_nonneg
      (add_nonneg (mul_nonneg hc.le (sq_nonneg _)) (mul_nonneg (zero_le_one.trans hb) (hpos _)))
      (Finset.sum_nonneg fun _ _ => hpos _))
  let F : V →L[ℝ] ℝ := (innerSL ℝ f).comp (P none)
  refine ⟨variationalSolution hco F, fun z => ?_⟩
  rw [← hB]
  exact variationalSolution_spec hco F z

private theorem heat_approx_bound {V : Submodule ℝ (Jet Ω T)}
    (hV : ∀ u : Jet Ω T, u ∈ V ↔ HasWeakSpatialPartials Ω T (u none) (fun i => u (some i)))
    {K : H Ω T →L[ℝ] H Ω T} (hK : ∀ u, ⇑(K u) =ᵐ[Qm Ω T] J u)
    (hT : 0 < T) {c b ε : ℝ} (hc : 0 < c) (hb : 1 ≤ b) (hε : 0 < ε) (f : H Ω T)
    (w : V) (he : ∀ z : V,
      c * ⟪w.val none, z.val none⟫ + b * ⟪K (w.val none), z.val none⟫ +
        (∑ i : Fin 3, ⟪K (w.val (some i)), z.val (some i)⟫) + ε * ⟪w, z⟫ = ⟪f, z.val none⟫) :
    c * ‖w.val none‖ ≤ ‖f‖ ∧ ε * ‖w‖ ^ 2 ≤ ‖f‖ ^ 2 / c ∧
      ∃ u : V, (∀ i, u.val i = K (w.val i)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), jetEnergy u.val t ≤ ‖f‖ ^ 2 / c := by
  have hpos (u : H Ω T) : 0 ≤ ⟪K u, u⟫ := by
    rw [qinner (hK u) (v := u) EventuallyEq.rfl, primitive_energy (Lp.memLp u) hT le_rfl]
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_two
  have hfull : c * ‖w.val none‖ ^ 2 + ε * ‖w‖ ^ 2 ≤ ‖f‖ * ‖w.val none‖ := by
    have hh := (he w).trans_le (real_inner_le_norm _ _)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
    have h1 := mul_nonneg (zero_le_one.trans hb) (hpos (w.val none))
    have h2 : 0 ≤ ∑ i : Fin 3, ⟪K (w.val (some i)), w.val (some i)⟫ :=
      Finset.sum_nonneg fun _ _ => hpos _
    linarith only [hh, h1, h2]
  have hv : c * ‖w.val none‖ ≤ ‖f‖ := by
    rcases (norm_nonneg (w.val none)).eq_or_lt with hz | hz
    · rw [← hz, mul_zero]; exact norm_nonneg _
    apply le_of_mul_le_mul_right _ hz
    rw [mul_assoc, ← sq]
    exact (le_add_of_nonneg_right (mul_nonneg hε.le (sq_nonneg _))).trans hfull
  refine ⟨hv, ?_, ?_⟩
  · calc
      _ ≤ ‖f‖ * ‖w.val none‖ :=
        (le_add_of_nonneg_left (mul_nonneg hc.le (sq_nonneg _))).trans hfull
      _ ≤ ‖f‖ * (‖f‖ / c) := mul_le_mul_of_nonneg_left ((le_div_iff₀' hc).mpr hv) (norm_nonneg _)
      _ = _ := by ring
  have hw := (hV _).mp w.property
  let Y : Jet Ω T := WithLp.toLp 2 fun i => K (w.val i)
  have hY : Y ∈ V := (hV _).mpr (spatial_congr (primitive_spatial hT hw)
    (hK (w.val none)).symm fun i => (hK (w.val (some i))).symm)
  refine ⟨⟨Y, hY⟩, fun _ => rfl, ?_⟩
  have heq (i) : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict Ω,
      Y i (x, t) = J (w.val i) (x, t) := by
    have hh : ⇑(K (w.val i)) =ᵐ[(volume.restrict Ω).prod (volume.restrict (Ioo 0 T))]
        J (w.val i) := by
      rw [Measure.prod_restrict]; exact hK _
    exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hh)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_all_iff.mpr heq] with s hs heq'
  let R := restrictTime (Ω := Ω) (T := T) (Ioo 0 s) measurableSet_Ioo
  have hR (u : H Ω T) : ⇑(R u) =ᵐ[Qm Ω T] (Prod.snd ⁻¹' Ioo 0 s).indicator u :=
    ((Lp.memLp u).indicator
      (measurableSet_Ioo.preimage measurable_snd).nullMeasurableSet).coeFn_toLp
  let W : Jet Ω T := WithLp.toLp 2 fun i => R (w.val i)
  have hW : W ∈ V := (hV _).mpr (spatial_congr (cut_spatial hw measurableSet_Ioo)
    (hR (w.val none)).symm fun i => (hR (w.val (some i))).symm)
  let z : V := ⟨W, hW⟩
  have hr (v u : H Ω T) : ⟪v, R u⟫ = ∫ r in cylinder Ω s, v r * u r := by
    rw [qinner (u := v) EventuallyEq.rfl (hR u)]
    have hset : cylinder Ω T ∩ (Prod.snd ⁻¹' Ioo 0 s) = cylinder Ω s := by
      ext p
      simp only [cylinder, mem_prod, mem_inter_iff, mem_preimage, mem_Ioo]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨h.1, h'⟩
      · rintro ⟨h₁, h₂, h₃⟩; exact ⟨⟨h₁,h₂,h₃.trans hs.2⟩,h₂,h₃⟩
    rw [← hset, ← setIntegral_indicator (measurableSet_Ioo.preimage measurable_snd)]
    simp only [indicator_mul_right]
  have hnn (v : H Ω T) : 0 ≤ ⟪v, R v⟫ := by
    rw [hr]; exact integral_nonneg fun _ => mul_self_nonneg _
  have hz : 0 ≤ ⟪w,z⟫ := by
    change 0 ≤ ⟪w.val,W⟫
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ => hnn _
  have hloc (i) : ⟪K (w.val i), R (w.val i)⟫ = (∫ x in Ω, Y i (x, s) ^ 2) / 2 := by
    rw [hr]
    have hl := ae_mono (Measure.restrict_mono
      (show cylinder Ω s ⊆ cylinder Ω T from prod_mono Subset.rfl
        (Ioo_subset_Ioo_right hs.2.le)) le_rfl) (hK (w.val i))
    refine (integral_congr_ae ?_).trans ((primitive_energy (Lp.memLp (w.val i)) hs.1 hs.2.le).trans
      (congrArg (· / 2) (integral_congr_ae ?_)))
    · filter_upwards [hl] with p hp; rw [hp]
    · filter_upwards [heq' i] with x hx; rw [hx]
  have hbd : 2 * c * ⟪f, R (w.val none)⟫ ≤
      ‖f‖ ^ 2 + c ^ 2 * ⟪w.val none, R (w.val none)⟫ := by
    have hnorm : ‖R (w.val none)‖ ^ 2 = ⟪w.val none, R (w.val none)⟫ := by
      rw [← real_inner_self_eq_norm_sq, qinner (hR _) (hR _),
        qinner (u := w.val none) EventuallyEq.rfl (hR _)]
      apply integral_congr_ae
      filter_upwards with r
      by_cases h : r.2 ∈ Ioo 0 s <;> simp [h]
    rw [← hnorm]
    nlinarith [mul_le_mul_of_nonneg_left (real_inner_le_norm f (R (w.val none))) hc.le,
      sq_nonneg (‖f‖ - c * ‖R (w.val none)‖)]
  have h := he z
  change c * ⟪w.val none, R (w.val none)⟫ + b * ⟪K (w.val none), R (w.val none)⟫ +
    (∑ i : Fin 3, ⟪K (w.val (some i)), R (w.val (some i))⟫) + ε * ⟪w,z⟫ =
      ⟪f, R (w.val none)⟫ at h
  simp_rw [hloc] at h
  rw [← Finset.sum_div] at h
  change jetEnergy Y s ≤ _
  rw [jetEnergy, Fintype.sum_option, le_div_iff₀ hc]
  have hb' := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ (∫ x in Ω, Y none (x, s) ^ 2) / 2 from
      div_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_two)
  have hc' := mul_nonneg (sq_nonneg c) (hnn (w.val none))
  linarith only [hbd, hc', congrArg (fun x => 2 * c * x) h,
    mul_le_mul_of_nonneg_left hb' hc.le, mul_nonneg hc.le (mul_nonneg hε.le hz)]

private theorem heat_limit {V : Submodule ℝ (Jet Ω T)} [CompleteSpace V]
    (hV : ∀ u : Jet Ω T, u ∈ V ↔ HasWeakSpatialPartials Ω T (u none) (fun i => u (some i)))
    {K : H Ω T →L[ℝ] H Ω T} (hK : ∀ u, ⇑(K u) =ᵐ[Qm Ω T] J u)
    (hT : 0 < T) {c b : ℝ} (hc : 0 < c) (hb : 1 ≤ b) (f : H Ω T) :
    ∃ (u : V) (v : H Ω T), u.val none = K v ∧ c * ‖v‖ ≤ ‖f‖ ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), jetEnergy u.val t ≤ ‖f‖ ^ 2 / c) ∧
      (∀ (A : H Ω T) (B : Option (Fin 3) → H Ω T),
        (∀ w : V, ⟪A, w.val none⟫ + (∑ i, ⟪B i, K (w.val i)⟫) = 0) →
          ⟪A, v⟫ + (∑ i, ⟪B i, u.val i⟫) = 0) ∧
      ∀ z : V, c * ⟪v, z.val none⟫ + b * ⟪u.val none, z.val none⟫ +
        (∑ i : Fin 3, ⟪u.val (some i), z.val (some i)⟫) = ⟪f, z.val none⟫ := by
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hε (n) : 0 < ε n := by unfold ε; positivity
  have hl : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose w hw using fun n => heat_approx (V := V) hK hT hc hb (hε n) f
  have hbound (n) := heat_approx_bound hV hK hT hc hb (hε n) f (w n) (hw n)
  choose y hy hy' using fun n => (hbound n).2.2
  have hv (n) : ‖(w n).val none‖ ≤ ‖f‖ / c := (le_div_iff₀' hc).mpr (hbound n).1
  have hu (n) : ‖y n‖ ≤ Real.sqrt (T * (‖f‖ ^ 2 / c)) := jetEnergy_bound hT _ (hy' n)
  obtain ⟨p, hp, v, hpv⟩ :=
    exists_subseq_tendsto_real_dual_of_norm_le (E := H Ω T)
      (x := fun n => (w n).val none) hv
  obtain ⟨q, hq, u, hqu⟩ :=
    exists_subseq_tendsto_real_dual_of_norm_le
      (x := fun n => y (p n)) (fun n => hu (p n))
  let r := fun n => p (q n)
  let P (i : Option (Fin 3)) : V →L[ℝ] H Ω T := (PiLp.proj 2 _ i).comp V.subtypeL
  have hx (d : H Ω T) : Tendsto (fun n => ⟪d, (w (r n)).val none⟫) atTop (𝓝 ⟪d, v⟫) :=
    (hpv (innerSL ℝ d)).comp hq.tendsto_atTop
  have hyL (i) (d : H Ω T) : Tendsto (fun n => ⟪d, (y (r n)).val i⟫) atTop (𝓝 ⟪d, u.val i⟫) :=
    hqu ((innerSL ℝ d).comp (P i))
  refine ⟨u, v, ?_, ?_, jetEnergy_limit (V := V) (y := fun n => y (r n))
    (fun n => hy' (r n)) hqu, ?_, ?_⟩
  · apply ext_inner_left ℝ
    intro d
    have hl' : Tendsto (fun n => ⟪d, K ((w (r n)).val none)⟫) atTop (𝓝 ⟪d, K v⟫) :=
      (hpv ((innerSL ℝ d).comp K)).comp hq.tendsto_atTop
    exact tendsto_nhds_unique (hyL none d) (hl'.congr' (.of_forall fun n => by simp only [hy]))
  · have h := le_of_tendsto (hx v) (b := ‖v‖ * (‖f‖ / c)) (Eventually.of_forall fun n =>
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hv (r n)) (norm_nonneg _)))
    rw [real_inner_self_eq_norm_sq, sq] at h
    rcases (norm_nonneg v).eq_or_lt with hz | hz
    · rw [← hz, mul_zero]; exact norm_nonneg _
    exact (le_div_iff₀' hc).mp (le_of_mul_le_mul_left h hz)
  · intro A B h
    have hlim := (hx A).add (tendsto_finsetSum Finset.univ fun i _ => hyL i (B i))
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (.of_forall fun n => by
      simpa only [hy] using (h (w (r n))).symm))
  · intro z
    have heps : Tendsto (fun n => ε (r n) * ⟪w (r n), z⟫) atTop (𝓝 0) := by
      have hzero : Tendsto (fun n => ε (r n) * ‖w (r n)‖) atTop (𝓝 0) := by
        have hn := hl.comp (hp.tendsto_atTop.comp hq.tendsto_atTop)
        have hroot := (hn.mul_const (‖f‖ ^ 2 / c)).sqrt
        simp only [zero_mul, Real.sqrt_zero] at hroot
        refine squeeze_zero (fun n => mul_nonneg (hε _).le (norm_nonneg _)) ?_ hroot
        intro n
        apply Real.le_sqrt_of_sq_le
        rw [mul_pow, sq (ε _), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hbound _).2.1 (hε _).le
      have hle (n) : ‖ε (r n) * ⟪w (r n), z⟫‖ ≤ ε (r n) * ‖w (r n)‖ * ‖z‖ := by
        rw [norm_mul, Real.norm_of_nonneg (hε _).le, mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (hε _).le
      exact squeeze_zero_norm hle (by simpa only [zero_mul] using hzero.mul_const ‖z‖)
    have hlim := (((hx (z.val none)).const_mul c).add ((hyL none (z.val none)).const_mul b)).add
      (tendsto_finsetSum Finset.univ fun i : Fin 3 => fun _ => hyL (some i) (z.val (some i)))
    have hfinal := hlim.add heps
    rw [add_zero] at hfinal
    rw [real_inner_comm (z.val none) v, real_inner_comm (z.val none) (u.val none)]
    simp_rw [real_inner_comm (z.val (some _)) (u.val (some _))]
    refine tendsto_nhds_unique hfinal (tendsto_const_nhds.congr' (.of_forall fun n => ?_))
    simp only [hy]
    rw [← hw (r n) z]
    simp only [real_inner_comm (z.val none), real_inner_comm (z.val (some _))]

private theorem variational_heat (hT : 0 < T)
    {c b : ℝ} (hc : 0 < c) (hb : 1 ≤ b) {f : SpaceTime → ℝ} (hf : MemLp f 2 (Qm Ω T)) :
    ∃ (u v : SpaceTime → ℝ) (d : Fin 3 → SpaceTime → ℝ),
      HasWeakTimeDerivInitial Ω T u v 0 ∧ HasWeakSpatialPartials Ω T u d ∧
      (∀ z dz, HasWeakSpatialPartials Ω T z dz →
        c * (∫ x in cylinder Ω T, v x * z x) + b * (∫ x in cylinder Ω T, u x * z x) +
          (∑ i, ∫ x in cylinder Ω T, d i x * dz i x) = ∫ x in cylinder Ω T, f x * z x) ∧
      c * lpNorm v 2 (Qm Ω T) ≤ lpNorm f 2 (Qm Ω T) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (∫ x in Ω, u (x, t) ^ 2) + ∑ i, ∫ x in Ω, d i (x, t) ^ 2 ≤
          lpNorm f 2 (Qm Ω T) ^ 2 / c) := by
  obtain ⟨V, hclosed, hV⟩ := spatial_graph Ω T
  have : CompleteSpace V := @IsClosed.completeSpace_coe _ _ _ _ hclosed
  obtain ⟨K, hK⟩ := primitive_operator Ω hT
  obtain ⟨u, v, hu, hv, hs, -, he⟩ := heat_limit hV hK hT hc hb (hf.toLp f)
  have hnorm : ‖hf.toLp f‖ = lpNorm f 2 (Qm Ω T) := by rw [Lp.norm_toLp, toReal_eLpNorm]
  rw [hnorm] at hs hv
  have htime : ⇑(u.val none) =ᵐ[Qm Ω T] J v := by rw [hu]; exact hK _
  refine ⟨u.val none, v, fun i => u.val (some i), time_of_primitive hT (Lp.memLp _)
    (Lp.memLp _) htime, (hV _).mp u.property, ?_, ?_, ?_⟩
  · intro z dz hz
    let Z : Jet Ω T := WithLp.toLp 2 (fun j : Option (Fin 3) =>
      j.elim (hz.1.toLp z) (fun i => (hz.2.1 i).toLp (dz i)))
    have hz₀ : ⇑(Z none) =ᵐ[Qm Ω T] z := hz.1.coeFn_toLp
    have hz' (i) : ⇑(Z (some i)) =ᵐ[Qm Ω T] dz i := (hz.2.1 i).coeFn_toLp
    have hzV : Z ∈ V := (hV _).mpr (spatial_congr hz hz₀.symm fun i => (hz' i).symm)
    have h := he ⟨Z, hzV⟩
    change c * ⟪v, Z none⟫ + b * ⟪u.val none, Z none⟫ +
        (∑ i : Fin 3, ⟪u.val (some i), Z (some i)⟫) = ⟪hf.toLp f, Z none⟫ at h
    rw [qinner hf.coeFn_toLp hz₀, qinner (u := v) EventuallyEq.rfl hz₀,
      qinner (u := u.val none) EventuallyEq.rfl hz₀] at h
    simp_rw [qinner (u := u.val (some _)) EventuallyEq.rfl (hz' _)] at h
    exact h
  · rwa [Lp.norm_def, toReal_eLpNorm] at hv
  · simpa only [jetEnergy, Fintype.sum_option] using hs

private theorem heat_bound (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T) {c b : ℝ}
    (hc : 0 < c) {f : SpaceTime → ℝ} (hf : MemLp f 2 (Qm Ω T))
    (ht : HasWeakTimeDerivInitial Ω T y g 0) (hy : HasWeakSpatialPartials Ω T y D)
    (he : ∀ z dz, HasWeakSpatialPartials Ω T z dz →
      c * (∫ x in cylinder Ω T, g x * z x) + b * (∫ x in cylinder Ω T, y x * z x) +
        (∑ i, ∫ x in cylinder Ω T, D i x * dz i x) = ∫ x in cylinder Ω T, f x * z x)
    (hs : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (∫ x in Ω, y (x, t) ^ 2) +
      ∑ i, ∫ x in Ω, D i (x, t) ^ 2 ≤ lpNorm f 2 (Qm Ω T) ^ 2 / c)
    {S : ℝ} (hS : 1 ≤ S) (hSob : SpatialEstimate Ω S) :
    HasNeumannLaplacian Ω T y D (fun z => c * g z + b * y z - f z) ∧
      b * lpNorm y 2 (Qm Ω T) ≤ lpNorm f 2 (Qm Ω T) ∧ MemLp y 4 (Qm Ω T) ∧
      lpNorm y 4 (Qm Ω T) ≤ (1 + T) * S / Real.sqrt c * lpNorm f 2 (Qm Ω T) := by
  let μ := volume.restrict Ω
  let ν := volume.restrict (Ioo 0 T)
  have hL : MemLp (fun z => c * g z + b * y z - f z) 2 (Qm Ω T) :=
    ((ht.2.1.const_mul c).add (ht.1.const_mul b)).sub hf
  have hp : 0 ≤ ∫ z in cylinder Ω T, g z * y z := by
    have h := primitive_unique_ae hΩ.isBounded hT ht
    have h' : (∫ z in cylinder Ω T, g z * y z) = ∫ z in cylinder Ω T, J g z * g z := by
      apply integral_congr_ae
      filter_upwards [h] with z hz
      rw [hz, mul_comm]
    rw [h', primitive_energy ht.2.1 hT le_rfl]
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_two
  refine ⟨⟨hy, hL, ?_⟩, ?_, ?_⟩
  · intro φ hφ
    let d := fun (i : Fin 3) z => fderiv ℝ φ z (EuclideanSpace.single i 1, 0)
    have hφ' : HasWeakSpatialPartials Ω T φ d := spatial_test hφ
    have h1 : Integrable (fun z => g z * φ z) (Qm Ω T) := ht.2.1.integrable_mul hφ'.1
    have h2 : Integrable (fun z => y z * φ z) (Qm Ω T) := ht.1.integrable_mul hφ'.1
    have h3 : Integrable (fun z => f z * φ z) (Qm Ω T) := hf.integrable_mul hφ'.1
    have hd (i) : Integrable (fun z => D i z * d i z) (Qm Ω T) :=
      (hy.2.1 i).integrable_mul (hφ'.2.1 i)
    have h1' : Integrable (fun z => c * (g z * φ z)) (Qm Ω T) := h1.const_mul c
    have h2' : Integrable (fun z => b * (y z * φ z)) (Qm Ω T) := h2.const_mul b
    have hi : Integrable (fun z => c * (g z * φ z) + b * (y z * φ z)) (Qm Ω T) := h1'.add h2'
    simp only [sub_mul, add_mul, mul_assoc]
    change (∫ z, c * (g z * φ z) + b * (y z * φ z) - f z * φ z ∂Qm Ω T) =
      -∫ z, ∑ i, D i z * d i z ∂Qm Ω T
    rw [integral_sub hi h3, integral_add h1' h2', integral_const_mul, integral_const_mul,
      integral_finsetSum _ (fun i _ => hd i)]
    have hz := he φ d hφ'
    unfold Qm
    linarith only [hz]
  · have hh := he y D hy
    have hgrad : 0 ≤ ∑ i, ∫ z in cylinder Ω T, D i z * D i z :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => mul_self_nonneg _
    have hfy : (∫ z in cylinder Ω T, f z * y z) ≤ lpNorm f 2 (Qm Ω T) * lpNorm y 2 (Qm Ω T) := by
      rw [← qinner hf.coeFn_toLp ht.1.coeFn_toLp, ← toReal_eLpNorm, ← toReal_eLpNorm,
        ← Lp.norm_toLp _ hf, ← Lp.norm_toLp _ ht.1]
      exact real_inner_le_norm _ _
    have hyy := norm_two_sq ht.1
    simp only [sq] at hyy
    rcases (lpNorm_nonneg (f := y) (p := 2) (μ := Qm Ω T)).eq_or_lt with hz | hz
    · rw [← hz, mul_zero]; exact lpNorm_nonneg
    apply le_of_mul_le_mul_right _ hz
    unfold Qm at *
    rw [mul_assoc, hyy]
    linarith only [hh, hgrad, hfy, mul_nonneg hc.le hp]
  · let R := S * (lpNorm f 2 (Qm Ω T) ^ 2 / c)
    have hR : 0 ≤ R := by unfold R; positivity
    have hpt : ∀ᵐ t ∂ν, MemLp (fun x => y (x, t)) 4 μ ∧
        (∫ x in Ω, ‖y (x, t)‖ ^ 4) ≤ R ^ 2 := by
      filter_upwards [hs, spatial_slices hy] with t h h'
      obtain ⟨h₄, h₄'⟩ := hSob _ _ h'.1 h'.2
      have hle : lpNorm (fun x => y (x, t)) 4 μ ^ 2 ≤ R := by
        refine h₄'.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hS))
        rw [norm_two_sq h'.1]
        simp_rw [norm_two_sq (h'.2 _).1]
        exact h
      have heq : lpNorm (fun x => y (x, t)) 4 μ ^ 4 = ∫ x in Ω, ‖y (x, t)‖ ^ 4 := by
        rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
          h₄.aestronglyMeasurable]
        simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Nat.cast_ofNat] using
          Real.rpow_inv_natCast_pow (n := 4) (integral_nonneg (μ := μ)
            (f := fun x => ‖y (x, t)‖ ^ 4) (fun x => by dsimp; positivity)) (by decide)
      refine ⟨h₄, ?_⟩
      rw [← heq, show 4 = (2 : ℕ) * 2 by decide, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) hle _
    have hym := ht.1.aestronglyMeasurable
    change AEStronglyMeasurable y (Qm Ω T) at hym
    rw [qprod] at hym ⊢
    have hF : AEStronglyMeasurable (fun z => ‖y z‖ ^ 4) (μ.prod ν) := hym.norm.pow 4
    have hi : Integrable (fun z => ‖y z‖ ^ 4) (μ.prod ν) := by
      apply (integrable_prod_iff' hF).mpr
      constructor
      · filter_upwards [hpt] with t h
        exact MemLp.integrable_norm_pow (p := 4) (by norm_num; exact h.1) (by decide)
      · simp only [norm_pow, norm_norm]
        apply (integrable_const (R ^ 2)).mono' hF.prod_swap.integral_prod_right'
        filter_upwards [hpt] with t h
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => by dsimp; positivity)]
        exact h.2
    constructor
    · apply (integrable_norm_rpow_iff hym (by norm_num) (by norm_num)).mp
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using hi
    apply (pow_le_pow_iff_left₀ lpNorm_nonneg (mul_nonneg (by positivity) lpNorm_nonneg)
      (by decide : 4 ≠ 0)).mp
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hym]
    have heq := Real.rpow_inv_natCast_pow (n := 4) (integral_nonneg (μ := μ.prod ν)
      (f := fun z => ‖y z‖ ^ 4) (fun _ => by dsimp; positivity)) (by decide)
    simp only [Nat.cast_ofNat] at heq
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    refine heq.trans_le ?_
    rw [integral_prod_symm _ hi]
    refine (integral_mono_ae hi.integral_prod_right (integrable_const (R ^ 2))
      (hpt.mono fun _ h => h.2)).trans ?_
    rw [integral_const, smul_eq_mul, show ν = _ from rfl, measureReal_restrict_apply_univ,
      Real.volume_real_Ioo, sub_zero, max_eq_left hT.le]
    have hbig : T ≤ (1 + T) ^ 4 := by
      exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀
        (le_add_of_nonneg_right hT.le) (by decide))
    have hbig' : S ^ 2 ≤ S ^ 4 := pow_le_pow_right₀ hS (by decide)
    rw [mul_pow _ _ 4, div_pow _ _ 4, mul_pow _ _ 4, show Real.sqrt c ^ 4 = c ^ 2 by
      rw [show 4 = (2 : ℕ) * 2 by decide, pow_mul, Real.sq_sqrt hc.le]]
    unfold R
    rw [qprod, mul_pow _ _ 2, div_pow _ _ 2, ← pow_mul, show 2 * 2 = (4 : ℕ) by decide]
    calc
      _ = (T * S ^ 2) / c ^ 2 * lpNorm f 2 (μ.prod ν) ^ 4 := by ring
      _ ≤ _ := by gcongr

/-- For `c > 0` on a smooth bounded tissue domain and `T > 0`, the equation
`c ∂ₜu - Δu + b u = f` with zero initial value and Neumann boundary condition has a solution
for every `b ≥ 1` and `f ∈ L²`. The `L²` norms of `c ∂ₜu` and `b u` are at most the `L²` norm
of `f`, and the `L⁴` norm of `u` is bounded by a fixed multiple of that norm independent of `b`. -/
public theorem heat_exists (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 1 ≤ b → ∀ f : SpaceTime → ℝ,
      MemLp f 2 (volume.restrict (cylinder Ω T)) → ∃ (u v : SpaceTime → ℝ)
      (d : Fin 3 → SpaceTime → ℝ), HasWeakTimeDerivInitial Ω T u v 0 ∧
      HasNeumannLaplacian Ω T u d (fun z => c * v z + b * u z - f z) ∧
      c * lpNorm v 2 (volume.restrict (cylinder Ω T)) ≤
        lpNorm f 2 (volume.restrict (cylinder Ω T)) ∧
      b * lpNorm u 2 (volume.restrict (cylinder Ω T)) ≤
        lpNorm f 2 (volume.restrict (cylinder Ω T)) ∧
      MemLp u 4 (volume.restrict (cylinder Ω T)) ∧
      lpNorm u 4 (volume.restrict (cylinder Ω T)) ≤
        C * lpNorm f 2 (volume.restrict (cylinder Ω T)) := by
  obtain ⟨S, hS, hSob⟩ := spatial_estimate hΩ
  refine ⟨(1 + T) * S / Real.sqrt c, by positivity, ?_⟩
  intro b hb f hf
  obtain ⟨u, v, d, ht, hd, he, hv, hs⟩ := variational_heat hT hc hb hf
  obtain ⟨hL, hu⟩ := heat_bound hΩ hT hc hf ht hd he hs hS hSob
  exact ⟨u, v, d, ht, hL, hv, hu⟩

/-- For zero initial data and a homogeneous Neumann equation `c yₜ + b y - Δy = 0` with
`c, b > 0` almost everywhere on an initial cylinder `0 < s ≤ T` of a smooth bounded domain,
the field, its weak time derivative, and its Laplacian vanish almost everywhere there. -/
public theorem heat_zero (hΩ : IsSmoothBoundedDomain Ω) (hs : 0 < s) (hsT : s ≤ T)
    {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (ht : HasWeakTimeDerivInitial Ω T y g 0) (hL : HasNeumannLaplacian Ω T y D L)
    (he : ∀ᵐ z ∂volume.restrict (cylinder Ω s), c * g z + b * y z - L z = 0) :
    y =ᵐ[volume.restrict (cylinder Ω s)] 0 ∧ g =ᵐ[volume.restrict (cylinder Ω s)] 0 ∧
      L =ᵐ[volume.restrict (cylinder Ω s)] 0 := by
  have ho : IsOpen Ω := by
    obtain ⟨ρ, hρ, heq, _⟩ := hΩ.exists_definingFunction
    rw [heq]; exact isOpen_lt hρ.continuous continuous_const
  have hq : IsOpen (cylinder Ω s) := ho.prod isOpen_Ioo
  have hsub : cylinder Ω s ⊆ cylinder Ω T := prod_mono Subset.rfl (Ioo_subset_Ioo_right hsT)
  have hr : Qm Ω s ≤ Qm Ω T := Measure.restrict_mono hsub le_rfl
  have hy := ht.1.mono_measure hr
  have hg := ht.2.1.mono_measure hr
  have hi : Integrable (fun z => L z * y z) (Qm Ω s) :=
    (hL.2.1.mono_measure hr).integrable_mul hy
  have hLn : (∫ z, L z * y z ∂Qm Ω s) ≤ 0 := by
    rw [qprod] at hi ⊢
    rw [integral_prod_symm _ hi]
    apply integral_nonpos_of_ae
    have hh : ae (volume.restrict (Ioo 0 s)) ≤ ae (volume.restrict (Ioo 0 T)) :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hsT) le_rfl)
    filter_upwards [hh (neumann_slices hΩ hL), hh (spatial_slices hL.1)] with t h1 h2
    have h := h1 _ _ h2.1 h2.2
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      integral_nonneg fun x => mul_self_nonneg (D i (x, t)))).trans h.le
  have hgn : 0 ≤ ∫ z, g z * y z ∂Qm Ω s := by
    have hj := ae_mono hr (primitive_unique_ae hΩ.isBounded (hs.trans_le hsT) ht)
    have h : (∫ z, g z * y z ∂Qm Ω s) = ∫ z in cylinder Ω s, J g z * g z := by
      apply integral_congr_ae
      filter_upwards [hj] with z hz
      rw [hz, mul_comm]
    rw [h, primitive_energy ht.2.1 hs hsT]
    exact div_nonneg (integral_nonneg fun x => sq_nonneg _) zero_le_two
  have h1 : Integrable (fun z => g z * y z) (Qm Ω s) := hg.integrable_mul hy
  have h2 : (∫ z, L z * y z ∂Qm Ω s) = c * (∫ z, g z * y z ∂Qm Ω s) +
      b * ∫ z, y z ^ 2 ∂Qm Ω s := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul c)
      (hy.integrable_sq.const_mul b)]
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [← sub_eq_zero.mp hz]
    ring
  have hn := integral_nonneg (μ := Qm Ω s) (f := fun z => y z ^ 2) (fun _ => sq_nonneg _)
  have hzero : (∫ z, y z ^ 2 ∂Qm Ω s) = 0 := by
    apply le_antisymm _ hn
    apply nonpos_of_mul_nonpos_right _ hb
    linarith only [h2, hLn, mul_nonneg hc.le hgn]
  have hy0 : y =ᵐ[Qm Ω s] 0 := by
    have hnorm := norm_two_sq hy
    rw [hzero] at hnorm
    exact (lpNorm_eq_zero hy (by norm_num)).mp (sq_eq_zero_iff.mp hnorm)
  have hg0 : g =ᵐ[Qm Ω s] 0 := by
    have : IsFiniteMeasure (Qm Ω s) := isFiniteMeasure_restrict.mpr
      (volume_cylinder_lt_top hΩ.isBounded s).ne
    apply (ae_restrict_iff' hq.measurableSet).mpr
    apply hq.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (μ := volume) (f := g) (IntegrableOn.locallyIntegrableOn (hg.integrable (by norm_num)))
    intro ψ hc hp hψ
    have hz : ∫ z in cylinder Ω T, y z * fderiv ℝ ψ z (0, 1) = 0 := by
      have h' (A : Set SpaceTime) (ha : cylinder Ω s ⊆ A) :
          (∫ z in A, y z * fderiv ℝ ψ z (0, 1)) = ∫ z, y z * fderiv ℝ ψ z (0, 1) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z h => by
          simp [fderiv_of_notMem_tsupport ℝ (show z ∉ tsupport ψ from
            fun h' => h (ha (hψ h')))]
      rw [h' _ hsub, ← h' _ Subset.rfl]
      exact (integral_congr_ae (hy0.mul (EventuallyEq.rfl (f := fun z =>
        fderiv ℝ ψ z (0, 1))))).trans (by simp)
    have h := ht.2.2.2 ψ ⟨hc, hp, hψ.trans (fun _ h =>
      ⟨mem_univ _, h.2.2.trans_le hsT⟩)⟩
    rw [hz, zero_add, setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hn => by
      rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport ψ from
        fun h' => hn (hsub (hψ h'))), mul_zero])] at h
    simpa [smul_eq_mul, mul_comm] using h
  refine ⟨hy0, hg0, ?_⟩
  filter_upwards [hy0, hg0, he] with z hz hg' he'
  simpa [hz, hg'] using he'

/-- On a smooth bounded tissue domain the cylinder Neumann identity extends to every test
field with square integrable weak spatial partials. -/
public theorem neumann_pair (hΩ : IsSmoothBoundedDomain Ω)
    (hy : HasNeumannLaplacian Ω T y D L) {v : SpaceTime → ℝ} {d : Fin 3 → SpaceTime → ℝ}
    (hv : HasWeakSpatialPartials Ω T v d) :
    (∫ z in cylinder Ω T, L z * v z) + (∑ i, ∫ z in cylinder Ω T, D i z * d i z) = 0 := by
  have hi : Integrable (fun z => L z * v z) (Qm Ω T) := hy.2.1.integrable_mul hv.1
  have hj (i) : Integrable (fun z => D i z * d i z) (Qm Ω T) :=
    (hy.1.2.1 i).integrable_mul (hv.2.1 i)
  change (∫ z, L z * v z ∂Qm Ω T) + (∑ i, ∫ z, D i z * d i z ∂Qm Ω T) = 0
  simp_rw [qprod] at hi hj ⊢
  rw [integral_prod_symm _ hi]
  simp_rw [integral_prod_symm _ (hj _)]
  rw [← integral_finsetSum _ (fun i _ => (hj i).integral_prod_right),
    ← integral_add hi.integral_prod_right (integrable_finsetSum _
      (fun i _ => (hj i).integral_prod_right))]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [neumann_slices hΩ hy, spatial_slices hv] with t h h'
  exact h _ _ h'.1 h'.2

private theorem test_primitive_pair (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T)
    {V : Submodule ℝ (Jet Ω T)}
    (hV : ∀ u : Jet Ω T, u ∈ V ↔ HasWeakSpatialPartials Ω T (u none) (fun i => u (some i)))
    {K : H Ω T →L[ℝ] H Ω T} (hK : ∀ u, ⇑(K u) =ᵐ[Qm Ω T] J u)
    (A : H Ω T) (B : Option (Fin 3) → H Ω T)
    (h : ∀ η : SpaceTime → ℝ, IsSpaceTimeTestFunction (univ ×ˢ Ioi 0) η →
      (∫ z in cylinder Ω T, A z * fderiv ℝ η z (0, 1)) +
        (∫ z in cylinder Ω T, B none z * η z) +
        (∑ i : Fin 3, ∫ z in cylinder Ω T,
          B (some i) z * fderiv ℝ η z (EuclideanSpace.single i 1, 0)) = 0) :
    ∀ w : V, ⟪A, w.val none⟫ + (∑ i, ⟪B i, K (w.val i)⟫) = 0 := by
  let C (i) := ContinuousLinearMap.adjoint K (B i)
  let P := A + C none
  have hi {v : SpaceTime → ℝ} (hv : MemLp v 2 (Qm Ω T)) (i) :
      (∫ z in cylinder Ω T, C i z * v z) = ∫ z in cylinder Ω T, B i z * J v z := by
    rw [← qinner (u := C i) EventuallyEq.rfl hv.coeFn_toLp]
    unfold C
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact qinner EventuallyEq.rfl ((hK _).trans (primitive_congr hv.coeFn_toLp))
  have hp {v : SpaceTime → ℝ} (hv : MemLp v 2 (Qm Ω T)) :
      (∫ z in cylinder Ω T, P z * v z) = (∫ z in cylinder Ω T, A z * v z) +
        ∫ z in cylinder Ω T, B none z * J v z := by
    rw [← hi hv none, ← qinner (u := P) EventuallyEq.rfl hv.coeFn_toLp,
      ← qinner (u := A) EventuallyEq.rfl hv.coeFn_toLp,
      ← qinner (u := C none) EventuallyEq.rfl hv.coeFn_toLp]
    exact inner_add_left _ _ _
  have hsep : ∀ φ : Space → ℝ, IsTestFunctionOn univ φ → ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 T →
      (∫ z in cylinder Ω T, P z * (φ z.1 * ψ z.2)) +
        (∑ i, ∫ z in cylinder Ω T, C (some i) z * (partialDeriv i φ z.1 * ψ z.2)) = 0 := by
    intro φ hφ ψ hc hc' hs
    obtain ⟨η, hη, he⟩ := primitive_product_test hT hφ hc hc' hs
    have hm {f : Space → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
        MemLp (fun z : SpaceTime => f z.1 * ψ z.2) 2 (Qm Ω T) := by
      have : IsFiniteMeasure (volume.restrict Ω) :=
        isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
      have hψ : MemLp ψ ⊤ (volume.restrict (Ioo 0 T)) :=
        hc.continuous.memLp_of_hasCompactSupport hc'
      rw [qprod]
      exact (hf.comp_fst _).mul (hψ.comp_snd _)
    have hd (i) : MemLp (partialDeriv i φ) 2 (volume.restrict Ω) :=
      ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hφ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _)
          (tsupport_fderiv_apply_subset ℝ _))
    have hmem : ∀ᵐ z ∂volume.restrict (cylinder Ω T), z.2 ∈ Ioo 0 T := by
      change ∀ᵐ z ∂Qm Ω T, z.2 ∈ Ioo 0 T
      rw [qprod]
      exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    rw [hp (hm (f := φ) (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1))]
    refine Eq.trans ?_ (h η hη)
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (integral_congr_ae ?_)
      (integral_congr_ae ?_)) (Finset.sum_congr rfl ?_)
    · filter_upwards [hmem] with z hz; rw [(he z hz).2.1]
    · filter_upwards [hmem] with z hz; rw [(he z hz).1]; rfl
    · intro i _
      rw [hi (hm (hd i))]
      apply integral_congr_ae
      filter_upwards [hmem] with z hz; rw [(he z hz).2.2 i]; rfl
  intro w
  have htest := separated_pairing (L := P) (D := fun i => C (some i)) hΩ (Lp.memLp P)
    (fun i => Lp.memLp _) hsep ((hV w.val).mp w.property)
  rw [Fintype.sum_option, ← add_assoc]
  have hinner (i) : ⟪B i, K (w.val i)⟫ = ⟪C i, w.val i⟫ :=
    (ContinuousLinearMap.adjoint_inner_left K _ _).symm
  simp_rw [hinner]
  rw [← inner_add_left, qinner (u := P) EventuallyEq.rfl (v := w.val none) EventuallyEq.rfl]
  simp_rw [qinner (u := C (some _)) EventuallyEq.rfl (v := w.val (some _)) EventuallyEq.rfl]
  exact htest

private theorem test_limit_pair (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T)
    (ht : HasWeakTimeDerivInitial Ω T y g 0) (hL : HasNeumannLaplacian Ω T y D L)
    (A : H Ω T) (B : Option (Fin 3) → H Ω T)
    (h : ∀ η : SpaceTime → ℝ, IsSpaceTimeTestFunction (univ ×ˢ Ioi 0) η →
      (∫ z in cylinder Ω T, A z * fderiv ℝ η z (0, 1)) +
        (∫ z in cylinder Ω T, B none z * η z) +
        (∑ i : Fin 3, ∫ z in cylinder Ω T,
          B (some i) z * fderiv ℝ η z (EuclideanSpace.single i 1, 0)) = 0) :
    (∫ z in cylinder Ω T, A z * g z) + (∫ z in cylinder Ω T, B none z * y z) +
      (∑ i : Fin 3, ∫ z in cylinder Ω T, B (some i) z * D i z) = 0 := by
  obtain ⟨V, hclosed, hV⟩ := spatial_graph Ω T
  have : CompleteSpace V := @IsClosed.completeSpace_coe _ _ _ _ hclosed
  obtain ⟨K, hK⟩ := primitive_operator Ω hT
  let G := ht.2.1.toLp g
  let Y := ht.1.toLp y
  let R := hL.2.1.toLp L
  let X : Jet Ω T := WithLp.toLp 2 fun i => i.elim Y (fun j => (hL.1.2.1 j).toLp _)
  have hY : ⇑(X none) =ᵐ[Qm Ω T] y := ht.1.coeFn_toLp
  have hG : ⇑G =ᵐ[Qm Ω T] g := ht.2.1.coeFn_toLp
  have hR : ⇑R =ᵐ[Qm Ω T] L := hL.2.1.coeFn_toLp
  have hX (i) : ⇑(X (some i)) =ᵐ[Qm Ω T] D i := (hL.1.2.1 i).coeFn_toLp
  have hx : X ∈ V := (hV _).mpr (spatial_congr hL.1 hY.symm fun i => (hX i).symm)
  have hxK : X none = K G := Lp.ext (hY.trans ((primitive_unique_ae hΩ.isBounded hT ht).trans
    ((hK G).trans (primitive_congr hG)).symm))
  obtain ⟨u, v, hK', -, -, hpair, he⟩ := heat_limit hV hK hT zero_lt_one le_rfl (G + Y - R)
  have htest (z : V) : ⟪v - G, z.val none⟫ + ⟪u.val - X, z.val⟫ = 0 := by
    have hh := he z
    have hne := neumann_pair hΩ hL ((hV _).mp z.property)
    have hsum : ⟪R, z.val none⟫ + (∑ i : Fin 3, ⟪X (some i), z.val (some i)⟫) = 0 := by
      rw [qinner hR (v := z.val none) EventuallyEq.rfl]
      simp_rw [qinner (hX _) (v := z.val (some _)) EventuallyEq.rfl]
      exact hne
    rw [inner_sub_left, inner_sub_left, PiLp.inner_apply, PiLp.inner_apply,
      Fintype.sum_option, Fintype.sum_option]
    rw [inner_sub_left, inner_add_left, one_mul, one_mul] at hh
    change ⟪v, z.val none⟫ - ⟪G, z.val none⟫ +
      ((⟪u.val none, z.val none⟫ + _) - (⟪Y, z.val none⟫ + _)) = 0
    linarith only [hh, hsum]
  have hu : u.val = X := by
    have hh := htest (u - ⟨X, hx⟩)
    change ⟪v - G, u.val none - X none⟫ + ⟪u.val - X, u.val - X⟫ = 0 at hh
    rw [hK', hxK, ← map_sub, real_inner_comm (K (v - G)) (v - G), qinner (hK _) (v := v - G)
      EventuallyEq.rfl, primitive_energy (Lp.memLp _) hT le_rfl, real_inner_self_eq_norm_sq] at hh
    have hn : 0 ≤ ∫ x in Ω, J (⇑(v - G)) (x, T) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith only [hh, hn, sq_nonneg ‖u.val - X‖])))
  have hv : v = G := by
    have ho : IsOpen Ω := by
      obtain ⟨ρ, hρ, hΩ', _⟩ := hΩ.exists_definingFunction
      rw [hΩ']; exact isOpen_lt hρ.continuous continuous_const
    have hq : IsOpen (cylinder Ω T) := ho.prod isOpen_Ioo
    have : IsFiniteMeasure (Qm Ω T) := isFiniteMeasure_restrict.mpr
      (volume_cylinder_lt_top hΩ.isBounded T).ne
    apply sub_eq_zero.mp
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 (Qm Ω T)).symm
    apply (ae_restrict_iff' hq.measurableSet).mpr
    apply hq.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := ⇑(v - G))
      (IntegrableOn.locallyIntegrableOn ((Lp.memLp (v - G)).integrable (by norm_num)))
    intro φ hφ hp hs
    have hφ' : IsSpaceTimeTestFunction univ φ := ⟨hφ, hp, subset_univ _⟩
    have ht' := spatial_test (Ω := Ω) (T := T) hφ'
    let Z : Jet Ω T := WithLp.toLp 2 fun i => i.elim (ht'.1.toLp φ)
      (fun j => (ht'.2.1 j).toLp _)
    have hz : ⇑(Z none) =ᵐ[Qm Ω T] φ := ht'.1.coeFn_toLp
    have hzV : Z ∈ V := (hV _).mpr (spatial_congr ht' hz.symm
      (fun i => (ht'.2.1 i).coeFn_toLp.symm))
    have hh : ⟪v - G, Z none⟫ + ⟪u.val - X, Z⟫ = 0 := htest ⟨Z, hzV⟩
    rw [hu, sub_self, inner_zero_left, add_zero, qinner (u := v - G) EventuallyEq.rfl hz,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from fun h => hx (hs h)),
          mul_zero])] at hh
    simpa only [smul_eq_mul, mul_comm] using hh
  have ht' := hpair A B (test_primitive_pair hΩ hT hV hK A B h)
  rw [hu, hv, Fintype.sum_option, ← add_assoc, qinner (u := A) EventuallyEq.rfl hG,
    qinner (u := B none) EventuallyEq.rfl hY] at ht'
  simp_rw [qinner (u := B (some _)) EventuallyEq.rfl (hX _)] at ht'
  exact ht'

/-- On a smooth bounded tissue cylinder with `T > 0`, an identity pairing square integrable
coefficients with a test and its time and spatial derivatives, valid for all smooth compact
tests supported strictly after zero, extends to zero-initial fields with square integrable
weak time derivative and Neumann Laplacian. -/
public theorem adjoint_test (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T)
    (ht : HasWeakTimeDerivInitial Ω T y g 0) (hL : HasNeumannLaplacian Ω T y D L)
    {A B : SpaceTime → ℝ} {F : Fin 3 → SpaceTime → ℝ}
    (ha : MemLp A 2 (volume.restrict (cylinder Ω T)))
    (hb : MemLp B 2 (volume.restrict (cylinder Ω T)))
    (hf : ∀ i, MemLp (F i) 2 (volume.restrict (cylinder Ω T)))
    (h : ∀ η : SpaceTime → ℝ, IsSpaceTimeTestFunction (univ ×ˢ Ioi 0) η →
      (∫ z in cylinder Ω T, A z * fderiv ℝ η z (0, 1)) + (∫ z in cylinder Ω T, B z * η z) +
        (∑ i : Fin 3, ∫ z in cylinder Ω T,
          F i z * fderiv ℝ η z (EuclideanSpace.single i 1, 0)) = 0) :
    (∫ z in cylinder Ω T, A z * g z) + (∫ z in cylinder Ω T, B z * y z) +
      (∑ i : Fin 3, ∫ z in cylinder Ω T, F i z * D i z) = 0 := by
  let a : H Ω T := ha.toLp A
  let b : Option (Fin 3) → H Ω T := fun i => i.elim (hb.toLp B) (fun j => (hf j).toLp _)
  have he {f : SpaceTime → ℝ} {v : H Ω T} (hv : ⇑v =ᵐ[Qm Ω T] f) (u : SpaceTime → ℝ) :
      (∫ z in cylinder Ω T, v z * u z) = ∫ z in cylinder Ω T, f z * u z := by
    apply integral_congr_ae
    filter_upwards [hv] with z hz; rw [hz]
  have h1 (u) := he (v := a) ha.coeFn_toLp u
  have h2 (u) := he (v := b none) hb.coeFn_toLp u
  have h3 (i) (u) := he (v := b (some i)) (hf i).coeFn_toLp u
  have hh := test_limit_pair hΩ hT ht hL a b (by
    intro η hη
    simp_rw [h1, h2, h3]
    exact h η hη)
  simp_rw [h1, h2, h3] at hh
  exact hh

end
end MathlibExt.Analysis.PDE.NeumannCylinder
