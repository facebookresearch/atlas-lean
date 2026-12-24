/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DrugWindowTumorControl
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import MathlibExt.Analysis.FunctionalAnalysis.EberleinSmulian

/-!
# Existence and adjoints for drug-window tumor control

Theorem 1 of Kovtanyuk, Kuttler, Koshel and Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, <https://doi.org/10.48550/arXiv.2407.08345>: under hypotheses
(i)–(ii) and the window compatibility condition (6), Problem (P) has a solution
(`exists_isOptimal`).

The proof is the direct method on triples `(y, g, u)` in `L²(Q) × L²(Q; ℝⁿ) × L²(0, T)`.

* Every supply has a state, by Lions' projection theorem applied to exponentially weighted test
  functions, with a norm bound that is uniform on bounded sets of supplies.
* Two states of the same supply have the same density: their difference is tested against the
  time primitives of its smooth Dirichlet approximants, which gives a Gronwall-type bound on
  successive time steps.
* A minimizing sequence can therefore be replaced by a bounded one with the same costs. A weakly
  convergent subsequence has an admissible limit, because the concentration at each time is a
  continuous linear functional of the supply, and the cost is weakly lower semicontinuous.

`exists_isAdjointState` derives the penalized optimality system by Hilbert-space duality and time
reversal.

## References

* [A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
  anti-tumor therapy model* (Theorems 1 and 4, equations (9) and (10))][kovtanyuk2024inversearxiv].
-/

open Real Set Filter Topology MeasureTheory
open scoped ContDiff Distributions InnerProductSpace
open Domains.Biology.CancerGenomics.DrugWindowConcentration
  Domains.Biology.CancerGenomics.DrugWindowTumorControl

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.DrugWindowTumorControlWanted

section Helpers

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev TimeSpace (n : ℕ) := ℝ × Space n
private abbrev Test {n : ℕ} (S : TopologicalSpace.Opens (TimeSpace n)) := 𝓓(S, ℝ)
private noncomputable abbrev Supply (T : ℝ) := Lp ℝ 2 (volume.restrict (Ioo 0 T))

private theorem norm_sq_eq_integral {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : X → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private theorem pairing_eq_integral {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b : Lp E 2 μ} {f g : X → E}
    (hf : ⇑a =ᵐ[μ] f) (hg : ⇑b =ᵐ[μ] g) :
    ⟪a, b⟫_ℝ = ∫ x, ⟪f x, g x⟫_ℝ ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf, hg] with x hx hy
  rw [hx, hy]

private theorem restrict_interval_finite (T : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
  isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne

private theorem memLp_supplyKernel {M : ℝ} (hM : 0 ≤ M) (T t : ℝ) :
    MemLp ((Ioo 0 t).indicator fun τ => exp (-M * (t - τ))) 2 (volume.restrict (Ioo 0 T)) := by
  have := restrict_interval_finite T
  apply MemLp.of_bound (C := 1)
  · exact ((by fun_prop : Measurable fun τ : ℝ => exp (-M * (t - τ))).indicator
      measurableSet_Ioo).aestronglyMeasurable
  · apply Eventually.of_forall
    intro τ
    by_cases hτ : τ ∈ Ioo 0 t
    · rw [indicator_of_mem hτ, Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hM) (sub_nonneg.2 hτ.2.le))
    · simp [indicator_of_notMem hτ]

private noncomputable def concentrationEval {M : ℝ} (hM : 0 ≤ M) (T t : ℝ) :
    Supply T →L[ℝ] ℝ :=
  InnerProductSpace.toDual ℝ (Supply T) ((memLp_supplyKernel hM T t).toLp _)

private theorem concentrationEval_eq {M T : ℝ} (hM : 0 ≤ M) {t : ℝ}
    (ht : t ∈ Icc 0 T) {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) :
    concentrationEval hM T t (hu.toLp u) = drugConcentration M u t := by
  rw [concentrationEval, InnerProductSpace.toDual_apply_apply,
    pairing_eq_integral (memLp_supplyKernel hM T t).coeFn_toLp hu.coeFn_toLp,
    drugConcentration_eq_integral, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo]
  have heq (τ : ℝ) : ⟪(Ioo 0 t).indicator (fun s => exp (-M * (t - s))) τ, u τ⟫_ℝ =
      (Ioo 0 t).indicator (fun s => exp (-M * (t - s)) * u s) τ := by
    by_cases hτ : τ ∈ Ioo 0 t <;> simp [hτ, mul_comm]
  simp_rw [heq]
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset]
  exact Ioo_subset_Ioo_right ht.2

private theorem bounded_concentrationEval {M : ℝ} (hM : 0 ≤ M) {T : ℝ} (hT : 0 ≤ T)
    (t : ℝ) (u : Supply T) :
    |concentrationEval hM T t u| ≤ √T * ‖u‖ := by
  let k := (memLp_supplyKernel hM T t).toLp _
  have hk : ‖k‖ ≤ √T := by
    have h : ‖k‖ ^ 2 ≤ T := by
      change ‖(memLp_supplyKernel hM T t).toLp _‖ ^ 2 ≤ T
      rw [norm_sq_eq_integral]
      calc
        _ ≤ ∫ _ : ℝ in Ioo 0 T, (1 : ℝ) := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
            (integrableOn_const measure_Ioo_lt_top.ne)
          apply Eventually.of_forall
          intro τ
          change ‖(Ioo 0 t).indicator (fun s => exp (-M * (t - s))) τ‖ ^ 2 ≤ 1
          by_cases hτ : τ ∈ Ioo 0 t
          · rw [indicator_of_mem hτ, Real.norm_of_nonneg (exp_pos _).le]
            have hle : exp (-M * (t - τ)) ≤ 1 := exp_le_one_iff.2
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hM) (sub_nonneg.2 hτ.2.le))
            nlinarith [exp_pos (-M * (t - τ))]
          · simp [indicator_of_notMem hτ]
        _ = T := by simp [Real.volume_real_Ioo_of_le hT]
    nlinarith [sq_sqrt hT, norm_nonneg k, sqrt_nonneg T]
  rw [concentrationEval, InnerProductSpace.toDual_apply_apply]
  exact (abs_real_inner_le_norm k u).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

private theorem exists_loadingSupply {n : ℕ} {P : Problem n} (hP : P.Hypotheses)
    (h6 : P.WindowCompatible) :
    ∃ u : ℝ → ℝ, MemLp u 2 (volume.restrict (Ioo 0 P.T)) ∧
      InWindow P.sPlus P.sMinus P.t₀ P.T (drugConcentration P.M₀ u) := by
  have := restrict_interval_finite P.T
  exact ⟨fun _ => loadingRate P.M₀ P.t₀ P.sMinus, memLp_const _,
    inWindow_loadingRate hP.M₀_pos hP.t₀_pos hP.sMinus_pos.le h6⟩

private noncomputable abbrev ScalarL2 {n : ℕ} (Ω : Set (Space n)) (T : ℝ) :=
  Lp ℝ 2 (volume.restrict (cylinder Ω T))

private noncomputable abbrev GradientL2 {n : ℕ} (Ω : Set (Space n)) (T : ℝ) :=
  Lp (Space n) 2 (volume.restrict (cylinder Ω T))

private noncomputable abbrev EnergyL2 {n : ℕ} (Ω : Set (Space n)) (T : ℝ) :=
  WithLp 2 (ScalarL2 Ω T × GradientL2 Ω T)

private def spatialDomain {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω) :
    TopologicalSpace.Opens (TimeSpace n) :=
  ⟨univ ×ˢ Ω, isOpen_univ.prod hΩ⟩

private def terminalDomain {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω) (T : ℝ) :
    TopologicalSpace.Opens (TimeSpace n) :=
  ⟨Iio T ×ˢ Ω, isOpen_Iio.prod hΩ⟩

private noncomputable def spatialGradient {n : ℕ} {S : TopologicalSpace.Opens (TimeSpace n)} :
    Test S →L[ℝ] 𝓓(S, Space n) :=
  letI i := ContinuousLinearMap.inr ℝ ℝ (Space n)
  letI restrictDerivative : (TimeSpace n →L[ℝ] ℝ) →L[ℝ] Space n :=
    (InnerProductSpace.toDual ℝ (Space n)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ (Space n) (TimeSpace n) ℝ).flip i)
  (TestFunction.postcompCLM restrictDerivative).comp (TestFunction.fderivCLM ℝ ⊤ ⊤)

private theorem spatialGradient_apply {n : ℕ} {S : TopologicalSpace.Opens (TimeSpace n)}
    (φ : Test S) (p : TimeSpace n) :
    spatialGradient φ p = gradient (fun x => φ (p.1, x)) p.2 := by
  have hd := ((φ.contDiff.differentiable (by simp)).differentiableAt (x := p)).hasFDerivAt
  have hc := hd.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  have h := hc.fderiv
  change fderiv ℝ (fun x => φ (p.1, x)) p.2 = _ at h
  simp [spatialGradient, gradient, h]

private noncomputable def timeDerivative {n : ℕ} {S : TopologicalSpace.Opens (TimeSpace n)} :
    Test S →L[ℝ] Test S :=
  TestFunction.lineDerivCLM ℝ (1, 0)

private theorem timeDerivative_apply {n : ℕ} {S : TopologicalSpace.Opens (TimeSpace n)}
    (φ : Test S) (p : TimeSpace n) :
    timeDerivative φ p = deriv (fun t => φ (t, p.2)) p.1 := by
  have hd := ((φ.contDiff.differentiable (by simp)).differentiableAt (x := p)).hasFDerivAt
  have hc := hd.comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
  rw [timeDerivative, TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le _ (by simp), ← fderiv_apply_one_eq_deriv]
  exact congrFun (congrArg DFunLike.coe hc.fderiv.symm) 1

private theorem test_memLp {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {S : TopologicalSpace.Opens X}
    (φ : 𝓓(S, E)) : MemLp φ 2 μ :=
  φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

private noncomputable def testL2 {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (S : TopologicalSpace.Opens X) :
    𝓓(S, E) →ₗ[ℝ] Lp E 2 μ where
  toFun φ := (test_memLp φ).toLp φ
  map_add' φ ψ := MemLp.toLp_add (test_memLp φ) (test_memLp ψ)
  map_smul' c φ := MemLp.toLp_const_smul c (test_memLp φ)

private noncomputable def testEnergy {n : ℕ} (Ω : Set (Space n)) (T : ℝ)
    (S : TopologicalSpace.Opens (TimeSpace n)) : Test S →ₗ[ℝ] EnergyL2 Ω T :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toLinearEquiv.toLinearMap.comp
    ((testL2 _ S).prod ((testL2 _ S).comp spatialGradient.toLinearMap))

private theorem testEnergy_fst_ae {n : ℕ} {Ω : Set (Space n)} {T : ℝ}
    {S : TopologicalSpace.Opens (TimeSpace n)} (φ : Test S) :
    ⇑(testEnergy Ω T S φ).fst =ᵐ[volume.restrict (cylinder Ω T)] φ :=
  (test_memLp φ).coeFn_toLp

private theorem testEnergy_snd_ae {n : ℕ} {Ω : Set (Space n)} {T : ℝ}
    {S : TopologicalSpace.Opens (TimeSpace n)} (φ : Test S) :
    ⇑(testEnergy Ω T S φ).snd =ᵐ[volume.restrict (cylinder Ω T)] spatialGradient φ :=
  (test_memLp (spatialGradient φ)).coeFn_toLp

private noncomputable def energySpace {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω) (T : ℝ) :
    Submodule ℝ (EnergyL2 Ω T) :=
  (testEnergy Ω T (spatialDomain hΩ)).range.topologicalClosure

private theorem energySpace_closed {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω) (T : ℝ) :
    IsClosed (energySpace hΩ T : Set (EnergyL2 Ω T)) :=
  isClosed_closure

private theorem dist_testEnergy_sq {n : ℕ} {Ω : Set (Space n)} {T : ℝ}
    {S : TopologicalSpace.Opens (TimeSpace n)} (φ : Test S)
    (z : EnergyL2 Ω T) :
    dist (testEnergy Ω T S φ) z ^ 2 = ∫ p in cylinder Ω T,
      ((φ p - z.fst p) ^ 2 + ‖spatialGradient φ p - z.snd p‖ ^ 2) := by
  rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
  have hf := (test_memLp (μ := volume.restrict (cylinder Ω T)) φ).sub (Lp.memLp z.fst)
  have hg := (test_memLp (μ := volume.restrict (cylinder Ω T)) (spatialGradient φ)).sub
    (Lp.memLp z.snd)
  have hf' : hf.toLp _ = (testEnergy Ω T S φ).fst - z.fst := by
    exact (MemLp.toLp_sub (test_memLp φ) (Lp.memLp z.fst)).trans
      (congrArg (fun v => (testEnergy Ω T S φ).fst - v) (Lp.toLp_coeFn _ _))
  have hg' : hg.toLp _ = (testEnergy Ω T S φ).snd - z.snd := by
    exact (MemLp.toLp_sub (test_memLp (spatialGradient φ)) (Lp.memLp z.snd)).trans
      (congrArg (fun v => (testEnergy Ω T S φ).snd - v) (Lp.toLp_coeFn _ _))
  rw [← hf', ← hg', norm_sq_eq_integral hf, norm_sq_eq_integral hg]
  simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  exact (integral_add hf.integrable_sq ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1
    hg)).symm

private theorem energySpace_iff {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω) {T : ℝ}
    (z : EnergyL2 Ω T) :
    z ∈ energySpace hΩ T ↔ IsDirichletEnergy Ω T (fun t x => z.fst (t, x))
      (fun t x => z.snd (t, x)) := by
  constructor
  · intro hz
    obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hz
    choose φ hφ using hv
    have ht : Tendsto (fun m => testEnergy Ω T (spatialDomain hΩ) (φ m)) atTop (𝓝 z) := by
      simpa only [hφ] using hlim
    refine ⟨Lp.memLp z.fst, Lp.memLp z.snd, fun m t x => φ m (t, x),
      fun m => ⟨(φ m).contDiff, (φ m).hasCompactSupport, (φ m).tsupport_subset⟩, ?_⟩
    have hd := (tendsto_iff_dist_tendsto_zero.1 ht).pow 2
    simpa [dist_testEnergy_sq, spatialGradient_apply] using hd
  · rintro ⟨_, _, φ, hφ, ht⟩
    let ψ (m : ℕ) : Test (spatialDomain hΩ) := ⟨_, (hφ m).1, (hφ m).2.1, (hφ m).2.2⟩
    have hd : Tendsto (fun m => dist (testEnergy Ω T (spatialDomain hΩ) (ψ m)) z ^ 2)
        atTop (𝓝 0) := by
      simp only [dist_testEnergy_sq, spatialGradient_apply]
      have hψ (m : ℕ) (q : TimeSpace n) : ψ m q = φ m q.1 q.2 := rfl
      simpa only [hψ] using ht
    refine mem_closure_of_tendsto (f := fun m => testEnergy Ω T (spatialDomain hΩ) (ψ m))
      (tendsto_iff_dist_tendsto_zero.2 ?_) (Eventually.of_forall (f := atTop) fun m => ⟨ψ m, rfl⟩)
    simpa [Function.comp_def, Real.sqrt_sq, dist_nonneg] using (continuous_sqrt.tendsto 0).comp hd

private theorem weakClosedImage {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {C : Set H} (hC : IsClosed C) (hconv : Convex ℝ C) :
    IsClosed (toWeakSpace ℝ H '' C) := by
  rw [← hC.closure_eq, hconv.toWeakSpace_closure ℝ]
  exact isClosed_closure

private theorem hilbert_weakSeqCompact_ball {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (R : ℝ) :
    IsSeqCompact (toWeakSpace ℝ H '' Metric.closedBall 0 R) := by
  let C : Set H := Metric.closedBall 0 R
  let W := toWeakSpace ℝ H '' C
  have hW : IsClosed W := weakClosedImage Metric.isClosed_closedBall (convex_closedBall _ _)
  apply MathlibExt.Analysis.FunctionalAnalysis.BanachSpaceWanted.eberlein_smulian.mp
  change IsCompact W
  rw [← hW.closure_eq]
  apply NormedSpace.isCompact_closure_of_isBounded ℝ H
  · rw [Set.preimage_image_eq _ (toWeakSpace ℝ H).injective]
    exact Metric.isBounded_closedBall
  · intro f _
    let D := InnerProductSpace.toDual ℝ H
    let x := D.symm ((WeakDual.toStrongDual f).comp D.toContinuousLinearEquiv.toContinuousLinearMap)
    refine ⟨toWeakSpace ℝ H x, ?_⟩
    apply WeakDual.toStrongDual.injective
    ext g
    change g x = WeakDual.toStrongDual f g
    let v := D.symm g
    have hv : D v = g := D.apply_symm_apply g
    rw [← hv]
    calc
      D v x = D x v := real_inner_comm x v
      _ = WeakDual.toStrongDual f (D v) := by
        have hx : D x = (WeakDual.toStrongDual f).comp
            D.toContinuousLinearEquiv.toContinuousLinearMap := D.apply_symm_apply _
        rw [hx]
        rfl

private theorem weak_eval_tendsto {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x : ℕ → H} {z : H} (h : Tendsto (fun j => toWeakSpace ℝ H (x j)) atTop
      (𝓝 (toWeakSpace ℝ H z))) (f : H →L[ℝ] ℝ) :
    Tendsto (fun j => f (x j)) atTop (𝓝 (f z)) :=
  (WeakBilin.eval_continuous (topDualPairing ℝ H).flip f).continuousAt.tendsto.comp h

private theorem weak_inner_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {x : ℕ → H} {z : H}
    (h : Tendsto (fun j => toWeakSpace ℝ H (x j)) atTop (𝓝 (toWeakSpace ℝ H z))) (v : H) :
    Tendsto (fun j => ⟪x j, v⟫_ℝ) atTop (𝓝 ⟪z, v⟫_ℝ) := by
  simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm v] using
    weak_eval_tendsto h (InnerProductSpace.toDual ℝ H v)

private theorem weak_map_tendsto {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] (A : H →L[ℝ] K) {f : ℕ → H} {z : H}
    (h : Tendsto (fun j => toWeakSpace ℝ H (f j)) atTop (𝓝 (toWeakSpace ℝ H z))) :
    Tendsto (fun j => toWeakSpace ℝ K (A (f j))) atTop (𝓝 (toWeakSpace ℝ K (A z))) :=
  (WeakSpace.map A).continuous.continuousAt.tendsto.comp h

private theorem weak_inner_tendsto_of_norm_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {x v : ℕ → H} {z w : H} {R : ℝ}
    (hx : Tendsto (fun j => toWeakSpace ℝ H (x j)) atTop (𝓝 (toWeakSpace ℝ H z)))
    (hR : ∀ j, ‖x j‖ ≤ R) (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun j => ⟪x j, v j⟫_ℝ) atTop (𝓝 ⟪z, w⟫_ℝ) := by
  have hzero : Tendsto (fun j => ⟪x j, v j - w⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun j => R * ‖v j - w‖) (fun j => ?_) ?_
    · exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hR j) (norm_nonneg _))
    · simpa using ((hv.sub tendsto_const_nhds).norm.const_mul R :
        Tendsto (fun j => R * ‖v j - w‖) atTop (𝓝 (R * ‖w - w‖)))
  simpa [inner_sub_right] using hzero.add (weak_inner_tendsto hx w)

private theorem continuous_growth {n : ℕ} {M : Model n} (hM : M.Hypotheses) :
    Continuous M.d := by
  apply continuous_iff_continuousAt.2
  intro x
  obtain ⟨L, hL⟩ := hM.lipschitzOnWith_d (|x| + 1)
  have hx : x ∈ interior (Icc (-(|x| + 1)) (|x| + 1)) := by
    rw [interior_Icc]
    exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  exact (hL.continuousOn x (interior_subset hx)).continuousAt (mem_interior_iff_mem_nhds.1 hx)

private theorem continuous_supplyConcentration {M T : ℝ} (hT : 0 ≤ T) (u : Supply T) :
    ContinuousOn (drugConcentration M u) (Icc 0 T) := by
  have := restrict_interval_finite T
  apply continuousOn_drugConcentration hT
  rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
  exact (Lp.memLp u).integrable (by norm_num)

private theorem concentrationEval_tendsto {M T : ℝ} (hM : 0 ≤ M) {t : ℝ}
    (ht : t ∈ Icc 0 T) {u : ℕ → Supply T} {v : Supply T}
    (hu : Tendsto (fun j => toWeakSpace ℝ (Supply T) (u j)) atTop
      (𝓝 (toWeakSpace ℝ (Supply T) v))) :
    Tendsto (fun j => drugConcentration M (u j) t) atTop (𝓝 (drugConcentration M v t)) := by
  have he (w : Supply T) : concentrationEval hM T t w = drugConcentration M w t := by
    simpa only [Lp.toLp_coeFn] using concentrationEval_eq hM ht (Lp.memLp w)
  simpa only [he] using weak_eval_tendsto hu (concentrationEval hM T t)

private theorem window_of_weak_tendsto {n : ℕ} {P : Problem n} (hP : P.Hypotheses)
    {u : ℕ → Supply P.T} {v : Supply P.T}
    (hu : Tendsto (fun j => toWeakSpace ℝ (Supply P.T) (u j)) atTop
      (𝓝 (toWeakSpace ℝ (Supply P.T) v)))
    (hw : ∀ j, InWindow P.sPlus P.sMinus P.t₀ P.T (drugConcentration P.M₀ (u j))) :
    InWindow P.sPlus P.sMinus P.t₀ P.T (drugConcentration P.M₀ v) := by
  constructor
  · intro t ht
    exact le_of_tendsto' (concentrationEval_tendsto hP.M₀_pos.le (Ioo_subset_Icc_self ht) hu)
      (fun j => (hw j).1 t ht)
  · intro t ht
    have ht' : t ∈ Icc 0 P.T := ⟨hP.t₀_pos.le.trans ht.1.le, ht.2.le⟩
    exact ge_of_tendsto' (concentrationEval_tendsto hP.M₀_pos.le ht' hu) (fun j => (hw j).2 t ht)

private theorem ae_cylinder {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω) (T : ℝ) :
    ∀ᵐ p ∂volume.restrict (cylinder Ω T), p ∈ cylinder Ω T :=
  self_mem_ae_restrict (measurableSet_Ioo.prod hΩ.measurableSet)

private theorem memLp_smul_of_bound {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {f : X → E} {c : X → ℝ}
    (hf : MemLp f 2 μ) (hc : AEStronglyMeasurable c μ) {B : ℝ}
    (hB : ∀ᵐ x ∂μ, |c x| ≤ B) :
    MemLp (fun x => c x • f x) 2 μ :=
  (memLp_top_of_bound hc B hB).smul hf

private theorem memLp_weightedGradient {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    {S : TopologicalSpace.Opens (TimeSpace n)} (φ : Test S) :
    MemLp (fun p => M.k p.2 • spatialGradient φ p) 2 (volume.restrict (cylinder M.Ω M.T)) := by
  obtain ⟨k₀, k₁, hk₀, hk⟩ := hM.k_bounds
  refine memLp_smul_of_bound (B := k₁) (test_memLp (spatialGradient φ))
    (hM.measurable_k.comp measurable_snd).aestronglyMeasurable ?_
  filter_upwards [ae_cylinder hM.isOpen_Ω M.T] with p hp
  obtain ⟨hlo, hhi⟩ := hk p.2 hp.2
  rwa [abs_of_nonneg (hk₀.le.trans hlo)]

private theorem growth_uniform_bound {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ B ≥ (0 : ℝ), ∀ (u : Supply M.T), ‖u‖ ≤ R → ∀ t ∈ Icc 0 M.T,
      |M.d (drugConcentration M.M₀ u t)| ≤ B := by
  let A := √M.T * R
  have hA : 0 ≤ A := mul_nonneg (sqrt_nonneg _) hR
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_growth hM).continuousOn
    (s := Icc (-A) A)
  refine ⟨max 0 B, le_max_left _ _, fun u hu t ht => ?_⟩
  have h := bounded_concentrationEval hM.M₀_pos.le hM.T_pos.le t u
  have he := concentrationEval_eq hM.M₀_pos.le ht (Lp.memLp u)
  rw [Lp.toLp_coeFn] at he
  rw [he] at h
  have h' : |drugConcentration M.M₀ u t| ≤ A := h.trans
    (mul_le_mul_of_nonneg_left hu (sqrt_nonneg _))
  exact (hB _ (abs_le.1 h')).trans (le_max_right _ _)

private theorem continuousOn_growth_cylinder {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    (u : Supply M.T) :
    ContinuousOn (fun p : TimeSpace n => M.d (drugConcentration M.M₀ u p.1))
      (cylinder M.Ω M.T) := by
  refine (continuous_growth hM).comp_continuousOn
    ((continuous_supplyConcentration hM.T_pos.le u).comp continuous_fst.continuousOn ?_)
  exact fun _ h => Ioo_subset_Icc_self h.1

private theorem memLp_reaction {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    (u : Supply M.T) {S : TopologicalSpace.Opens (TimeSpace n)} (φ : Test S) :
    MemLp (fun p => M.d (drugConcentration M.M₀ u p.1) * φ p) 2
      (volume.restrict (cylinder M.Ω M.T)) := by
  obtain ⟨B, _, hB⟩ := growth_uniform_bound hM (norm_nonneg u)
  refine memLp_smul_of_bound (B := B) (test_memLp φ)
    ((continuousOn_growth_cylinder hM u).aestronglyMeasurable
      (measurableSet_Ioo.prod hM.isOpen_Ω.measurableSet)) ?_
  filter_upwards [ae_cylinder hM.isOpen_Ω M.T] with p hp
  exact hB u le_rfl p.1 (Ioo_subset_Icc_self hp.1)

private noncomputable def weakTest {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    (u : Supply M.T) {S : TopologicalSpace.Opens (TimeSpace n)} (φ : Test S) :
    EnergyL2 M.Ω M.T :=
  WithLp.toLp 2
    (((test_memLp (timeDerivative φ)).neg.sub (memLp_reaction hM u φ)).toLp _,
      (memLp_weightedGradient hM φ).toLp _)

private theorem weakTest_eq_integral {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    (u : Supply M.T) {S : TopologicalSpace.Opens (TimeSpace n)} (φ : Test S)
    (z : EnergyL2 M.Ω M.T) :
    ⟪z, weakTest hM u φ⟫_ℝ = ∫ p in cylinder M.Ω M.T,
      (-(z.fst p * deriv (fun t => φ (t, p.2)) p.1) +
        M.k p.2 * inner ℝ (z.snd p) (gradient (fun x => φ (p.1, x)) p.2) -
        M.d (drugConcentration M.M₀ u p.1) * z.fst p * φ p) := by
  let a := weakTest hM u φ
  change ⟪z, a⟫_ℝ = _
  rw [WithLp.prod_inner_apply]
  change ⟪z.fst, a.fst⟫_ℝ + ⟪z.snd, a.snd⟫_ℝ = _
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
    ← integral_add (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) z.fst a.fst)
      (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) z.snd a.snd)]
  have h₁ : ⇑a.fst =ᵐ[volume.restrict (cylinder M.Ω M.T)]
      fun p => - timeDerivative φ p - M.d (drugConcentration M.M₀ u p.1) * φ p :=
    ((test_memLp (timeDerivative φ)).neg.sub (memLp_reaction hM u φ)).coeFn_toLp
  have h₂ : ⇑a.snd =ᵐ[volume.restrict (cylinder M.Ω M.T)] fun p => M.k p.2 • spatialGradient φ p :=
    (memLp_weightedGradient hM φ).coeFn_toLp
  apply integral_congr_ae
  filter_upwards [h₁, h₂] with p hp hp'
  rw [hp, hp', real_inner_smul_right, spatialGradient_apply, timeDerivative_apply]
  change (-deriv (fun t => φ (t, p.2)) p.1 - M.d (drugConcentration M.M₀ u p.1) * φ p) *
    z.fst p + _ = _
  ring

private theorem reaction_tendsto {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    {S : TopologicalSpace.Opens (TimeSpace n)} (φ : Test S) {u : ℕ → Supply M.T} {v : Supply M.T}
    (hu : Tendsto (fun j => toWeakSpace ℝ (Supply M.T) (u j)) atTop
      (𝓝 (toWeakSpace ℝ (Supply M.T) v))) {R : ℝ}
    (hR : ∀ j, ‖u j‖ ≤ R) (hvR : ‖v‖ ≤ R) :
    Tendsto (fun j => (memLp_reaction hM (u j) φ).toLp _) atTop
      (𝓝 ((memLp_reaction hM v φ).toLp _)) := by
  let c (w : Supply M.T) (p : TimeSpace n) := M.d (drugConcentration M.M₀ w p.1)
  let f (w : Supply M.T) (p : TimeSpace n) := c w p * φ p
  have hf (w : Supply M.T) : MemLp (f w) 2 (volume.restrict (cylinder M.Ω M.T)) :=
    memLp_reaction hM w φ
  obtain ⟨B, hB₀, hB⟩ := growth_uniform_bound hM ((norm_nonneg v).trans hvR)
  apply tendsto_iff_dist_tendsto_zero.2
  have hd (j : ℕ) : dist ((hf (u j)).toLp _) ((hf v).toLp _) ^ 2 =
      ∫ p in cylinder M.Ω M.T, (f (u j) p - f v p) ^ 2 := by
    rw [dist_eq_norm, ← MemLp.toLp_sub (hf (u j)) (hf v), norm_sq_eq_integral]
    simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  have hlim : Tendsto (fun j => ∫ p in cylinder M.Ω M.T, (f (u j) p - f v p) ^ 2)
      atTop (𝓝 0) := by
    rw [← integral_zero (α := TimeSpace n) (μ := volume.restrict (cylinder M.Ω M.T)) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun p => (2 * B) ^ 2 * φ p ^ 2)
      (fun j => ((hf (u j)).sub (hf v)).aestronglyMeasurable.pow 2)
      ((test_memLp φ).integrable_sq.const_mul _) (fun j => ?_) ?_
    · filter_upwards [ae_cylinder hM.isOpen_Ω M.T] with p hp
      have ht := Ioo_subset_Icc_self hp.1
      have hcd : |c (u j) p - c v p| ≤ 2 * B :=
        (abs_sub _ _).trans (by linarith [hB (u j) (hR j) p.1 ht, hB v hvR p.1 ht])
      rw [Real.norm_of_nonneg (sq_nonneg _), show f (u j) p - f v p =
        (c (u j) p - c v p) * φ p by unfold f; ring, mul_pow]
      exact mul_le_mul_of_nonneg_right (by
        nlinarith [abs_nonneg (c (u j) p - c v p), sq_abs (c (u j) p - c v p)]) (sq_nonneg _)
    · filter_upwards [ae_cylinder hM.isOpen_Ω M.T] with p hp
      have hc : Tendsto (fun j => c (u j) p) atTop (𝓝 (c v p)) :=
        (continuous_growth hM).continuousAt.tendsto.comp
          (concentrationEval_tendsto hM.M₀_pos.le (Ioo_subset_Icc_self hp.1) hu)
      have hd := (hc.mul_const (φ p)).sub
        (tendsto_const_nhds (x := c v p * φ p) (f := atTop))
      simpa [f] using hd.pow 2
  rw [← funext hd] at hlim
  simpa [Function.comp_def, sqrt_sq, dist_nonneg] using (continuous_sqrt.tendsto 0).comp hlim

private theorem weakTest_tendsto {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    {S : TopologicalSpace.Opens (TimeSpace n)} (φ : Test S) {u : ℕ → Supply M.T} {v : Supply M.T}
    (hu : Tendsto (fun j => toWeakSpace ℝ (Supply M.T) (u j)) atTop
      (𝓝 (toWeakSpace ℝ (Supply M.T) v))) {R : ℝ}
    (hR : ∀ j, ‖u j‖ ≤ R) (hvR : ‖v‖ ≤ R) :
    Tendsto (fun j => weakTest hM (u j) φ) atTop (𝓝 (weakTest hM v φ)) := by
  have ha (w : Supply M.T) :
      ((test_memLp (timeDerivative φ)).neg.sub (memLp_reaction hM w φ)).toLp _ =
        (test_memLp (timeDerivative φ)).neg.toLp _ - (memLp_reaction hM w φ).toLp _ :=
    MemLp.toLp_sub _ _
  simp only [weakTest, ha]
  exact (WithLp.prod_continuous_toLp 2 _ _).continuousAt.tendsto.comp
    ((tendsto_const_nhds.sub (reaction_tendsto hM φ hu hR hvR)).prodMk_nhds tendsto_const_nhds)

private theorem admissible_congr {n : ℕ} {P : Problem n} (hP : P.Hypotheses)
    {y y' : ℝ → Space n → ℝ} {g g' : ℝ → Space n → Space n} {u u' : ℝ → ℝ}
    (hy : Function.uncurry y =ᵐ[volume.restrict (cylinder P.Ω P.T)] Function.uncurry y')
    (hg : Function.uncurry g =ᵐ[volume.restrict (cylinder P.Ω P.T)] Function.uncurry g')
    (hu : u =ᵐ[volume.restrict (Ioo 0 P.T)] u')
    (h : P.IsAdmissible y g u) : P.IsAdmissible y' g' u' := by
  obtain ⟨huLp, ⟨⟨hyLp, hgLp, φ, hφ, hlim⟩, hweak⟩, hwindow⟩ := h
  have huLp' := huLp.ae_eq hu
  have he (t : ℝ) (ht : t ∈ Icc 0 P.T) :
      drugConcentration P.M₀ u t = drugConcentration P.M₀ u' t := by
    rw [← concentrationEval_eq hP.M₀_pos.le ht huLp, ← concentrationEval_eq hP.M₀_pos.le ht huLp',
      MemLp.toLp_congr _ _ hu]
  refine ⟨huLp', ⟨⟨hyLp.ae_eq hy, hgLp.ae_eq hg, φ, hφ, ?_⟩, ?_⟩, ?_, ?_⟩
  · convert hlim using 1
    funext j
    apply integral_congr_ae
    filter_upwards [hy, hg] with p hp hp'
    change y p.1 p.2 = y' p.1 p.2 at hp
    change g p.1 p.2 = g' p.1 p.2 at hp'
    rw [hp, hp']
  · intro ψ hψ
    rw [← hweak ψ hψ]
    apply integral_congr_ae
    filter_upwards [ae_cylinder hP.isOpen_Ω P.T, hy, hg] with p hp hpy hpg
    change y p.1 p.2 = y' p.1 p.2 at hpy
    change g p.1 p.2 = g' p.1 p.2 at hpg
    rw [hpy, hpg, he p.1 (Ioo_subset_Icc_self hp.1)]
  · intro t ht
    rw [← he t (Ioo_subset_Icc_self ht)]
    exact hwindow.1 t ht
  · intro t ht
    rw [← he t ⟨hP.t₀_pos.le.trans ht.1.le, ht.2.le⟩]
    exact hwindow.2 t ht

private noncomputable abbrev TripleL2 {n : ℕ} (P : Problem n) :=
  WithLp 2 (EnergyL2 P.Ω P.T × Supply P.T)

private def feasible {n : ℕ} (P : Problem n) (w : TripleL2 P) : Prop :=
  P.IsAdmissible (fun t x => w.fst.fst (t, x)) (fun t x => w.fst.snd (t, x)) w.snd

private theorem feasible_iff {n : ℕ} {P : Problem n} (hP : P.Hypotheses) (w : TripleL2 P) :
    feasible P w ↔ w.fst ∈ energySpace hP.isOpen_Ω P.T ∧
      (∀ φ : Test (terminalDomain hP.isOpen_Ω P.T),
        ⟪w.fst, weakTest hP.toHypotheses w.snd φ⟫_ℝ = ∫ x in P.Ω, P.y₀ x * φ (0, x)) ∧
      InWindow P.sPlus P.sMinus P.t₀ P.T (drugConcentration P.M₀ w.snd) := by
  refine ⟨fun h => ⟨(energySpace_iff hP.isOpen_Ω _).2 h.2.1.1, ?_, h.2.2⟩,
    fun h => ⟨Lp.memLp w.snd, ⟨(energySpace_iff hP.isOpen_Ω _).1 h.1, ?_⟩, h.2.2⟩⟩
  · intro φ
    rw [weakTest_eq_integral]
    exact h.2.1.2 (fun t x => φ (t, x))
      ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
  · intro φ hφ
    let ψ : Test (terminalDomain hP.isOpen_Ω P.T) := ⟨_, hφ.1, hφ.2.1, hφ.2.2⟩
    have hψ (p : TimeSpace n) : ψ p = φ p.1 p.2 := rfl
    simpa only [weakTest_eq_integral, hψ] using h.2.1 ψ

private theorem feasible_of_weak_tendsto {n : ℕ} {P : Problem n} (hP : P.Hypotheses)
    {x : ℕ → TripleL2 P} {z : TripleL2 P} {R : ℝ}
    (hx : Tendsto (fun j => toWeakSpace ℝ (TripleL2 P) (x j)) atTop
      (𝓝 (toWeakSpace ℝ (TripleL2 P) z))) (hf : ∀ j, feasible P (x j))
    (hR : ∀ j, ‖x j‖ ≤ R) (hzR : ‖z‖ ≤ R) :
    feasible P z := by
  have hstate := weak_map_tendsto (WithLp.fstL 2 ℝ _ _) hx
  have hsupply := weak_map_tendsto (WithLp.sndL 2 ℝ _ _) hx
  simp only [feasible_iff hP] at hf ⊢
  refine ⟨?_, ?_, window_of_weak_tendsto hP hsupply (fun j => (hf j).2.2)⟩
  · have hclosed := weakClosedImage (energySpace_closed hP.isOpen_Ω P.T)
      (energySpace hP.isOpen_Ω P.T).convex
    obtain ⟨v, hv, he⟩ := hclosed.mem_of_tendsto hstate
      (Eventually.of_forall fun j => ⟨(x j).fst, (hf j).1, rfl⟩)
    have he' : v = z.fst := (toWeakSpace ℝ _).injective he
    exact he' ▸ hv
  · intro φ
    have hv := weakTest_tendsto hP.toHypotheses φ hsupply
      (fun j => (WithLp.norm_snd_le _ (x j)).trans (hR j)) ((WithLp.norm_snd_le _ z).trans hzR)
    have hlim := weak_inner_tendsto_of_norm_tendsto hstate
      (fun j => (WithLp.norm_fst_le _ (x j)).trans (hR j)) hv
    have he : (fun j => ⟪(x j).fst, weakTest hP.toHypotheses (x j).snd φ⟫_ℝ) =
        fun _ => ∫ x in P.Ω, P.y₀ x * φ (0, x) := funext fun j => (hf j).2.1 φ
    change Tendsto (fun j => ⟪(x j).fst, weakTest hP.toHypotheses (x j).snd φ⟫_ℝ) atTop
      (𝓝 ⟪z.fst, weakTest hP.toHypotheses z.snd φ⟫_ℝ) at hlim
    rw [he] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

private noncomputable def costL2 {n : ℕ} (P : Problem n) (w : TripleL2 P) : ℝ :=
  P.cost (fun t x => w.fst.fst (t, x)) w.snd

private theorem cost_congr {n : ℕ} (P : Problem n)
    {y y' : ℝ → Space n → ℝ} {u u' : ℝ → ℝ}
    (hy : Function.uncurry y =ᵐ[volume.restrict (cylinder P.Ω P.T)] Function.uncurry y')
    (hu : u =ᵐ[volume.restrict (Ioo 0 P.T)] u') :
    P.cost y u = P.cost y' u' := by
  unfold Problem.cost
  congr 2
  · exact integral_congr_ae (hy.mono fun _ hp => congrArg (fun a : ℝ => a ^ 2) hp)
  · exact integral_congr_ae (hu.mono fun _ ht => congrArg (fun a : ℝ => a ^ 2) ht)

private theorem integral_sq_eq_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℝ 2 μ) : ∫ t, u t ^ 2 ∂μ = ‖u‖ ^ 2 := by
  simpa only [Lp.toLp_coeFn, Real.norm_eq_abs, sq_abs] using
    (norm_sq_eq_integral (Lp.memLp u)).symm

private theorem costL2_eq {n : ℕ} {P : Problem n} (w : TripleL2 P) :
    costL2 P w = (1 / 2) * ‖w.fst.fst‖ ^ 2 + (P.controlCost / 2) * ‖w.snd‖ ^ 2 :=
  congrArg₂ (· + ·) (congrArg ((1 / 2) * ·) (integral_sq_eq_norm_sq w.fst.fst))
    (congrArg ((P.controlCost / 2) * ·) (integral_sq_eq_norm_sq w.snd))

private theorem costL2_weak_le {n : ℕ} {P : Problem n} (hP : P.Hypotheses)
    {x : ℕ → TripleL2 P} {z : TripleL2 P} {a : ℝ}
    (hx : Tendsto (fun j => toWeakSpace ℝ (TripleL2 P) (x j)) atTop
      (𝓝 (toWeakSpace ℝ (TripleL2 P) z)))
    (hc : Tendsto (fun j => costL2 P (x j)) atTop (𝓝 a)) :
    costL2 P z ≤ a := by
  have hy := weak_map_tendsto
    ((WithLp.fstL 2 ℝ (ScalarL2 P.Ω P.T) (GradientL2 P.Ω P.T)).comp
      (WithLp.fstL 2 ℝ _ _)) hx
  have hu := weak_map_tendsto (WithLp.sndL 2 ℝ _ _) hx
  have hv := (weak_inner_tendsto hy z.fst.fst).add
    ((weak_inner_tendsto hu z.snd).const_mul P.controlCost)
  have hlim := hv.sub (tendsto_const_nhds (x :=
    (1 / 2) * ‖z.fst.fst‖ ^ 2 + (P.controlCost / 2) * ‖z.snd‖ ^ 2))
  have hle (j : ℕ) :
      ⟪(x j).fst.fst, z.fst.fst⟫_ℝ + P.controlCost * ⟪(x j).snd, z.snd⟫_ℝ -
        ((1 / 2) * ‖z.fst.fst‖ ^ 2 + (P.controlCost / 2) * ‖z.snd‖ ^ 2) ≤ costL2 P (x j) := by
    have ih {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v w : H) :
        2 * ⟪v, w⟫_ℝ ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
      have hh := norm_sub_sq_real v w
      linarith [sq_nonneg ‖v - w‖]
    rw [costL2_eq]
    linarith [ih (x j).fst.fst z.fst.fst,
      mul_le_mul_of_nonneg_left (ih (x j).snd z.snd) hP.controlCost_pos.le]
  change Tendsto (fun j => ⟪(x j).fst.fst, z.fst.fst⟫_ℝ +
    P.controlCost * ⟪(x j).snd, z.snd⟫_ℝ - _) atTop
    (𝓝 (⟪z.fst.fst, z.fst.fst⟫_ℝ + P.controlCost * ⟪z.snd, z.snd⟫_ℝ - _)) at hlim
  have h := le_of_tendsto_of_tendsto' hlim hc hle
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  rw [costL2_eq]
  linarith

private theorem packing_admissible {n : ℕ} {P : Problem n} (hP : P.Hypotheses)
    {y : ℝ → Space n → ℝ} {g : ℝ → Space n → Space n} {u : ℝ → ℝ}
    (h : P.IsAdmissible y g u) :
    ∃ w : TripleL2 P, feasible P w ∧ costL2 P w = P.cost y u := by
  let hu := h.1
  let hy := h.2.1.1.1
  let hg := h.2.1.1.2.1
  let w : TripleL2 P := WithLp.toLp 2 (WithLp.toLp 2 (hy.toLp _, hg.toLp _), hu.toLp _)
  exact ⟨w, admissible_congr hP hy.coeFn_toLp.symm hg.coeFn_toLp.symm hu.coeFn_toLp.symm h,
    cost_congr P hy.coeFn_toLp hu.coeFn_toLp⟩

private theorem exists_isOptimal_of_bounded_sublevels {n : ℕ} {P : Problem n} (hP : P.Hypotheses)
    (hne : ∃ w, feasible P w)
    (hb : ∀ C : ℝ, ∃ R : ℝ, ∀ w : TripleL2 P, feasible P w → costL2 P w ≤ C →
      ∃ w', feasible P w' ∧ costL2 P w' = costL2 P w ∧ ‖w'‖ ≤ R) :
    ∃ y g u, P.IsOptimal y g u := by
  let C := costL2 P '' {w | feasible P w}
  have hC : C.Nonempty := by
    obtain ⟨w, hw⟩ := hne
    exact ⟨_, w, hw, rfl⟩
  have hC₀ : BddBelow C := ⟨0, by
    rintro _ ⟨w, -, rfl⟩
    exact P.cost_nonneg hP.controlCost_pos.le _ _⟩
  obtain ⟨a, ha, halim, haC⟩ := exists_seq_tendsto_sInf hC hC₀
  choose w hw hwa using haC
  obtain ⟨R, hR⟩ := hb (a 0)
  choose w' hw' hwc hb' using fun j => hR _ (hw j) (by rw [hwa]; exact ha (Nat.zero_le j))
  obtain ⟨z', ⟨z, hz, rfl⟩, l, hl, hlim⟩ := (hilbert_weakSeqCompact_ball (H := TripleL2 P) R)
    (fun j => ⟨w' j, by simpa using hb' j, rfl⟩)
  have hz' : ‖z‖ ≤ R := by simpa using hz
  have hf := feasible_of_weak_tendsto hP hlim (fun j => hw' (l j)) (fun j => hb' (l j)) hz'
  have hcost := costL2_weak_le hP hlim (by
    simpa only [Function.comp_def, hwc, hwa] using halim.comp hl.tendsto_atTop)
  refine ⟨_, _, _, hf, fun y g u hadm => ?_⟩
  obtain ⟨w'', hw'', hc'⟩ := packing_admissible hP hadm
  exact hcost.trans (hc' ▸ csInf_le hC₀ (show costL2 P w'' ∈ C from ⟨w'', hw'', rfl⟩))

private theorem exists_inner_eq_of_bound {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : V →ₗ[ℝ] H) (L : V →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v, ‖L v‖ ≤ C * ‖A v‖) :
    ∃ z : H, ‖z‖ ≤ C ∧ ∀ v, ⟪z, A v⟫_ℝ = L v := by
  have hk : A.ker ≤ L.ker := by
    intro v hv
    have hz := h v
    rw [LinearMap.mem_ker.1 hv, norm_zero, mul_zero, norm_le_zero_iff] at hz
    exact LinearMap.mem_ker.2 hz
  let f := (A.ker.liftQ L hk).comp A.quotKerEquivRange.symm.toLinearMap
  have hf (v : V) : f (A.rangeRestrict v) = L v := by
    have he : A.quotKerEquivRange (A.ker.mkQ v) = A.rangeRestrict v := rfl
    rw [← he]
    exact congrArg (A.ker.liftQ L hk) (A.quotKerEquivRange.symm_apply_apply _)
  have hb (w : A.range) : ‖f w‖ ≤ C * ‖w‖ := by
    rcases w with ⟨_, v, rfl⟩
    exact (congrArg norm (hf v)).symm ▸ h v
  let F := f.mkContinuous C hb
  obtain ⟨G, hG, hnorm⟩ := exists_extension_norm_eq A.range F
  let z := (InnerProductSpace.toDual ℝ H).symm G
  refine ⟨z, ?_, fun v => ?_⟩
  · rw [show ‖z‖ = ‖G‖ from LinearIsometryEquiv.norm_map _ _, hnorm]
    exact LinearMap.mkContinuous_norm_le _ hC _
  · rw [InnerProductSpace.toDual_symm_apply]
    exact (hG (A.rangeRestrict v)).trans (hf v)

private theorem memLp_terminalTrace {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    {S : TopologicalSpace.Opens (TimeSpace n)} (φ : Test S) :
    MemLp (fun x => φ (0, x)) 2 (volume.restrict M.Ω) := by
  have : IsFiniteMeasure (volume.restrict M.Ω) :=
    isFiniteMeasure_restrict.2 hM.isBounded_Ω.measure_lt_top.ne
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hc : Continuous (fun x => φ (0, x)) :=
    φ.continuous.comp (continuous_const.prodMk continuous_id)
  exact MemLp.of_bound hc.aestronglyMeasurable C (Eventually.of_forall fun x => hC (0, x))

private noncomputable def traceL2 {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    (S : TopologicalSpace.Opens (TimeSpace n)) :
    Test S →ₗ[ℝ] Lp ℝ 2 (volume.restrict M.Ω) where
  toFun φ := (memLp_terminalTrace hM φ).toLp _
  map_add' φ ψ := MemLp.toLp_add (memLp_terminalTrace hM φ) (memLp_terminalTrace hM ψ)
  map_smul' c φ := MemLp.toLp_const_smul c (memLp_terminalTrace hM φ)

private theorem traceL2_pairing {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    {S : TopologicalSpace.Opens (TimeSpace n)} (φ : Test S) :
    ⟪hM.memLp_y₀.toLp M.y₀, traceL2 hM S φ⟫_ℝ =
      ∫ x in M.Ω, M.y₀ x * φ (0, x) := by
  change ⟪hM.memLp_y₀.toLp M.y₀, (memLp_terminalTrace hM φ).toLp _⟫_ℝ = _
  rw [pairing_eq_integral hM.memLp_y₀.coeFn_toLp (memLp_terminalTrace hM φ).coeFn_toLp]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => mul_comm _ _

private noncomputable def weightedTest {n : ℕ} {S : TopologicalSpace.Opens (TimeSpace n)}
    (B : ℝ) (φ : Test S) : Test S :=
  ⟨fun p => exp (2 * B * p.1) * φ p,
    (by fun_prop : ContDiff ℝ ∞ (fun p : TimeSpace n => exp (2 * B * p.1))).mul φ.contDiff,
    φ.hasCompactSupport.mul_left, tsupport_mul_subset_right.trans φ.tsupport_subset⟩

private theorem weightedTest_apply {n : ℕ} {S : TopologicalSpace.Opens (TimeSpace n)}
    (B : ℝ) (φ : Test S) (p : TimeSpace n) :
    weightedTest B φ p = exp (2 * B * p.1) * φ p := rfl

private theorem spatialGradient_weightedTest {n : ℕ} {S : TopologicalSpace.Opens (TimeSpace n)}
    (B : ℝ) (φ : Test S) (p : TimeSpace n) :
    spatialGradient (weightedTest B φ) p = exp (2 * B * p.1) • spatialGradient φ p := by
  rw [spatialGradient_apply, spatialGradient_apply]
  have hd := ((φ.contDiff.differentiable (by simp)).differentiableAt (x := p)).hasFDerivAt
  have hc := (hd.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2))
  have he := hc.const_mul (exp (2 * B * p.1))
  change HasFDerivAt (fun x => weightedTest B φ (p.1, x)) _ p.2 at he
  change HasFDerivAt (fun x => φ (p.1, x)) _ p.2 at hc
  rw [gradient, gradient, he.fderiv, hc.fderiv, map_smul]

private theorem testEnergy_norm_sq {n : ℕ} {Ω : Set (Space n)} {T : ℝ}
    {S : TopologicalSpace.Opens (TimeSpace n)} (φ : Test S) :
    ‖testEnergy Ω T S φ‖ ^ 2 =
      ∫ p in cylinder Ω T, (φ p ^ 2 + ‖spatialGradient φ p‖ ^ 2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(test_memLp φ).toLp φ‖ ^ 2 +
    ‖(test_memLp (spatialGradient φ)).toLp (spatialGradient φ)‖ ^ 2 = _
  rw [norm_sq_eq_integral, norm_sq_eq_integral]
  simp only [Real.norm_eq_abs, sq_abs]
  exact (integral_add (test_memLp φ).integrable_sq
    ((memLp_two_iff_integrable_sq_norm (test_memLp (spatialGradient φ)).aestronglyMeasurable).1
      (test_memLp (spatialGradient φ)))).symm

private theorem integrable_weightedTime {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    (B : ℝ) (φ : Test (terminalDomain hM.isOpen_Ω M.T)) :
    Integrable (fun p => exp (2 * B * p.1) * (B * φ p ^ 2 + φ p * timeDerivative φ p))
      (volume.restrict (cylinder M.Ω M.T)) := by
  have hc : Continuous (fun p : TimeSpace n =>
      exp (2 * B * p.1) * (B * φ p ^ 2 + φ p * timeDerivative φ p)) :=
    (by fun_prop : Continuous fun p : TimeSpace n => exp (2 * B * p.1)).mul
      (((φ.continuous.pow 2).const_mul B).add (φ.continuous.mul (timeDerivative φ).continuous))
  have hp : HasCompactSupport (fun p => φ p ^ 2) := by
    rw [show (fun p => φ p ^ 2) = ⇑φ * ⇑φ from funext fun _ => pow_two _]
    exact φ.hasCompactSupport.mul_right
  have hs : HasCompactSupport (fun p =>
      exp (2 * B * p.1) * (B * φ p ^ 2 + φ p * timeDerivative φ p)) :=
    HasCompactSupport.mul_left ((HasCompactSupport.mul_left (f := fun _ => B) hp).add
      φ.hasCompactSupport.mul_right)
  exact (hc.integrable_of_hasCompactSupport hs).integrableOn

private theorem weighted_time_identity {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    (B : ℝ) (φ : Test (terminalDomain hM.isOpen_Ω M.T)) :
    (∫ p in cylinder M.Ω M.T, exp (2 * B * p.1) *
      (B * φ p ^ 2 + φ p * timeDerivative φ p)) =
      -(1 / 2) * ‖traceL2 hM _ φ‖ ^ 2 := by
  let f (p : TimeSpace n) := exp (2 * B * p.1) * (B * φ p ^ 2 + φ p * timeDerivative φ p)
  have hf : Integrable f (volume.restrict (cylinder M.Ω M.T)) := integrable_weightedTime hM B φ
  change (∫ p, f p ∂volume.restrict (cylinder M.Ω M.T)) = _
  have hμ : volume.restrict (cylinder M.Ω M.T) =
      (volume.restrict (Ioo 0 M.T)).prod (volume.restrict M.Ω) := by
    change ((volume : Measure ℝ).prod (volume : Measure (Space n))).restrict
      (Ioo 0 M.T ×ˢ M.Ω) = _
    rw [Measure.prod_restrict]
  rw [hμ] at hf ⊢
  rw [integral_prod_symm _ hf]
  have hh (x : Space n) : (∫ t in Ioo 0 M.T, f (t, x)) = -(1 / 2) * φ (0, x) ^ 2 := by
    have hT : φ (M.T, x) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      (lt_irrefl M.T) (φ.tsupport_subset h).1
    have hd (t : ℝ) : HasDerivAt (fun s => exp (2 * B * s) * (φ (s, x) ^ 2 / 2))
        (f (t, x)) t := by
      have hφ : DifferentiableAt ℝ (fun s => φ (s, x)) t :=
        (φ.contDiff.differentiable (by simp)).differentiableAt.comp t
          (differentiable_id.differentiableAt.prodMk (differentiableAt_const _))
      have hW := (((hasDerivAt_id t).const_mul (2 * B)).exp)
      convert hW.mul (hφ.hasDerivAt.pow 2 |>.div_const 2) using 1
      · rfl
      · unfold f
        rw [timeDerivative_apply]
        change exp (2 * B * t) * (B * φ (t, x) ^ 2 +
          φ (t, x) * deriv (fun s => φ (s, x)) t) = _
        simp only [id_eq, Pi.pow_apply]
        ring
    have hfi : Continuous fun t => f (t, x) := (by unfold f; fun_prop)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hM.T_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hfi.intervalIntegrable _ _),
      hT]
    simp
    ring
  simp_rw [hh]
  rw [integral_const_mul]
  congr 1
  exact (integral_congr_ae ((memLp_terminalTrace hM φ).coeFn_toLp.symm.mono fun _ hx =>
      congrArg (fun a : ℝ => a ^ 2) hx)).trans (integral_sq_eq_norm_sq (traceL2 hM _ φ))

private theorem testEnergy_mem_energySpace {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω) (T : ℝ)
    (φ : Test (terminalDomain hΩ T)) :
    testEnergy Ω T _ φ ∈ energySpace hΩ T := by
  let ψ : Test (spatialDomain hΩ) := ⟨φ, φ.contDiff, φ.hasCompactSupport,
    φ.tsupport_subset.trans (prod_mono (subset_univ _) Subset.rfl)⟩
  apply Submodule.le_topologicalClosure
  refine ⟨ψ, ?_⟩
  have hψ (p : TimeSpace n) : ψ p = φ p := rfl
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [testEnergy_fst_ae ψ, testEnergy_fst_ae φ] with p hp hq
    exact hp.trans ((hψ p).trans hq.symm)
  · apply Lp.ext
    filter_upwards [testEnergy_snd_ae ψ, testEnergy_snd_ae φ] with p hp hq
    change (testEnergy Ω T _ ψ).snd p = (testEnergy Ω T _ φ).snd p
    rw [hp, hq, spatialGradient_apply, spatialGradient_apply]
    rfl

private theorem weightedTest_norm_le {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {T B : ℝ} (hB : 0 ≤ B) (φ : Test (terminalDomain hΩ T)) :
    ‖testEnergy Ω T _ (weightedTest B φ)‖ ≤ exp (2 * B * T) * ‖testEnergy Ω T _ φ‖ := by
  have h : ‖testEnergy Ω T _ (weightedTest B φ)‖ ^ 2 ≤
      (exp (2 * B * T) * ‖testEnergy Ω T _ φ‖) ^ 2 := by
    rw [mul_pow, testEnergy_norm_sq, testEnergy_norm_sq, ← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun p =>
      add_nonneg (sq_nonneg (weightedTest B φ p)) (sq_nonneg _))
    · exact ((test_memLp φ).integrable_sq.add
        ((memLp_two_iff_integrable_sq_norm
          (test_memLp (spatialGradient φ)).aestronglyMeasurable).1
          (test_memLp (spatialGradient φ)))).const_mul _
    · filter_upwards [ae_cylinder hΩ T] with p hp
      have hW := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp.1.2.le (by positivity : 0 ≤ 2 * B))
      simp only [weightedTest_apply, spatialGradient_weightedTest, norm_smul, Real.norm_eq_abs,
        abs_of_pos (exp_pos _), mul_pow, ← mul_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le hW 2)
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact le_of_sq_le_sq h (mul_nonneg (exp_pos _).le (norm_nonneg _))

private theorem weightedTest_coercive {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    (u : Supply M.T) {B k₀ : ℝ} (hB : 0 ≤ B)
    (hB' : ∀ t ∈ Icc 0 M.T, M.d (drugConcentration M.M₀ u t) + 1 ≤ B)
    (hk₀ : 0 ≤ k₀) (hk : ∀ x ∈ M.Ω, k₀ ≤ M.k x)
    (φ : Test (terminalDomain hM.isOpen_Ω M.T)) :
    min 1 k₀ * ‖testEnergy M.Ω M.T _ φ‖ ^ 2 + (1 / 2) * ‖traceL2 hM _ φ‖ ^ 2 ≤
      ⟪testEnergy M.Ω M.T _ (weightedTest B φ), weakTest hM u φ⟫_ℝ := by
  let ψ := weightedTest B φ
  let z := testEnergy M.Ω M.T _ ψ
  let a := weakTest hM u φ
  let F (p : TimeSpace n) :=
    inner ℝ (z.fst p) (a.fst p) + inner ℝ (z.snd p) (a.snd p)
  let H (p : TimeSpace n) :=
    exp (2 * B * p.1) * (B * φ p ^ 2 + φ p * timeDerivative φ p)
  have hi : Integrable F (volume.restrict (cylinder M.Ω M.T)) :=
    (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) z.fst a.fst).add
      (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) z.snd a.snd)
  have hH := integrable_weightedTime hM B φ
  have h₁ : ⇑a.fst =ᵐ[volume.restrict (cylinder M.Ω M.T)]
      fun p => -timeDerivative φ p - M.d (drugConcentration M.M₀ u p.1) * φ p :=
    ((test_memLp (timeDerivative φ)).neg.sub (memLp_reaction hM u φ)).coeFn_toLp
  have h₂ : ⇑a.snd =ᵐ[volume.restrict (cylinder M.Ω M.T)]
      fun p => M.k p.2 • spatialGradient φ p :=
    (memLp_weightedGradient hM φ).coeFn_toLp
  have hpair : ⟪z, a⟫_ℝ = ∫ p in cylinder M.Ω M.T, F p := by
    rw [WithLp.prod_inner_apply]
    exact (integral_add (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) z.fst a.fst)
      (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) z.snd a.snd)).symm
  have hle : (∫ p in cylinder M.Ω M.T, min 1 k₀ * (φ p ^ 2 + ‖spatialGradient φ p‖ ^ 2)) ≤
      ∫ p in cylinder M.Ω M.T, F p + H p := by
    apply integral_mono_of_nonneg (Eventually.of_forall fun p => mul_nonneg
      (le_min zero_le_one hk₀) (add_nonneg (sq_nonneg (φ p)) (sq_nonneg _))) (hi.add hH)
    filter_upwards [ae_cylinder hM.isOpen_Ω M.T, testEnergy_fst_ae ψ, testEnergy_snd_ae ψ, h₁, h₂]
      with p hp hz₁ hz₂ ha₁ ha₂
    have hW : 1 ≤ exp (2 * B * p.1) :=
      one_le_exp_iff.mpr (mul_nonneg (by positivity) hp.1.1.le)
    have hc := hB' p.1 (Ioo_subset_Icc_self hp.1)
    have hk' := hk p.2 hp.2
    change min 1 k₀ * (φ p ^ 2 + ‖spatialGradient φ p‖ ^ 2) ≤ F p + H p
    unfold F H
    rw [hz₁, hz₂, ha₁, ha₂, weightedTest_apply, spatialGradient_weightedTest,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    change _ ≤ (-timeDerivative φ p - M.d (drugConcentration M.M₀ u p.1) * φ p) *
      (exp (2 * B * p.1) * φ p) +
      exp (2 * B * p.1) * (M.k p.2 * ‖spatialGradient φ p‖ ^ 2) + H p
    unfold H
    have hpoly : min 1 k₀ * (φ p ^ 2 + ‖spatialGradient φ p‖ ^ 2) ≤
        (B - M.d (drugConcentration M.M₀ u p.1)) * φ p ^ 2 +
          M.k p.2 * ‖spatialGradient φ p‖ ^ 2 := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right
        ((min_le_left _ _).trans (by linarith)) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hk') (sq_nonneg _))
    calc
      _ ≤ exp (2 * B * p.1) * (min 1 k₀ * (φ p ^ 2 + ‖spatialGradient φ p‖ ^ 2)) :=
        le_mul_of_one_le_left (by positivity [le_min zero_le_one hk₀]) hW
      _ ≤ exp (2 * B * p.1) * _ := mul_le_mul_of_nonneg_left hpoly (exp_pos _).le
      _ = _ := by ring
  rw [integral_const_mul, integral_add hi hH] at hle
  rw [← testEnergy_norm_sq, ← hpair, weighted_time_identity hM B φ] at hle
  exact le_sub_iff_add_le.mp (by linarith [hle] :
    min 1 k₀ * ‖testEnergy M.Ω M.T _ φ‖ ^ 2 ≤
      ⟪z, a⟫_ℝ - (1 / 2) * ‖traceL2 hM _ φ‖ ^ 2)

private noncomputable def mulTestL2 {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {S : TopologicalSpace.Opens X} (c : X → ℝ)
    (hc : ∀ φ : 𝓓(S, E), MemLp (fun p => c p • φ p) 2 μ) :
    𝓓(S, E) →ₗ[ℝ] Lp E 2 μ where
  toFun φ := (hc φ).toLp _
  map_add' φ ψ := by
    calc
      _ = ((hc φ).add (hc ψ)).toLp _ := by
        apply MemLp.toLp_congr
        exact Eventually.of_forall fun p => smul_add _ _ _
      _ = _ := MemLp.toLp_add _ _
  map_smul' a φ := by
    calc
      _ = ((hc φ).const_smul a).toLp _ := by
        apply MemLp.toLp_congr
        exact Eventually.of_forall fun p => smul_comm (c p) a (φ p)
      _ = _ := MemLp.toLp_const_smul _ _

private noncomputable def weakTestMap {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    (u : Supply M.T) (S : TopologicalSpace.Opens (TimeSpace n)) :
    Test S →ₗ[ℝ] EnergyL2 M.Ω M.T :=
  let μ := volume.restrict (cylinder M.Ω M.T)
  let r : Test S →ₗ[ℝ] ScalarL2 M.Ω M.T :=
    mulTestL2 (μ := μ) (S := S) (E := ℝ)
      (fun p => M.d (drugConcentration M.M₀ u p.1)) (fun ψ => memLp_reaction hM u ψ)
  let f : Test S →ₗ[ℝ] ScalarL2 M.Ω M.T := (-(testL2 μ S).comp timeDerivative.toLinearMap) - r
  let g : 𝓓(S, Space n) →ₗ[ℝ] GradientL2 M.Ω M.T :=
    mulTestL2 (μ := μ) (S := S) (E := Space n) (fun p => M.k p.2) (fun ψ => by
      obtain ⟨k₀, k₁, hk₀, hk⟩ := hM.k_bounds
      refine memLp_smul_of_bound (B := k₁) (test_memLp ψ)
        (hM.measurable_k.comp measurable_snd).aestronglyMeasurable ?_
      filter_upwards [ae_cylinder hM.isOpen_Ω M.T] with p hp
      exact (abs_of_nonneg (hk₀.le.trans (hk p.2 hp.2).1)).trans_le (hk p.2 hp.2).2)
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toLinearEquiv.toLinearMap.comp
    (f.prod (g.comp spatialGradient.toLinearMap))

private theorem weakTestMap_apply {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    (u : Supply M.T) {S : TopologicalSpace.Opens (TimeSpace n)} (φ : Test S) :
    weakTestMap hM u S φ = weakTest hM u φ := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  apply Prod.ext
  · change -(test_memLp (timeDerivative φ)).toLp _ - (memLp_reaction hM u φ).toLp _ =
      ((test_memLp (timeDerivative φ)).neg.sub (memLp_reaction hM u φ)).toLp _
    exact ((MemLp.toLp_sub _ _).trans (congrArg (· - _) (MemLp.toLp_neg _))).symm
  · rfl

private theorem inner_projection_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : Submodule ℝ H) [K.HasOrthogonalProjection] (z : K) (w : H) :
    ⟪z, K.orthogonalProjectionOnto w⟫_ℝ = ⟪(z : H), w⟫_ℝ := by
  have h := K.starProjection_inner_eq_zero w z z.property
  rw [inner_sub_left, sub_eq_zero] at h
  change ⟪(z : H), K.starProjection w⟫_ℝ = _
  exact (real_inner_comm _ _).symm.trans (h.symm.trans (real_inner_comm _ _))

private theorem exists_stateL2 {n : ℕ} {M : Model n} (hM : M.Hypotheses) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ Cst : ℝ, ∀ u : Supply M.T, ‖u‖ ≤ R → ∃ z : EnergyL2 M.Ω M.T,
      z ∈ energySpace hM.isOpen_Ω M.T ∧ ‖z‖ ≤ Cst ∧
      ∀ φ : Test (terminalDomain hM.isOpen_Ω M.T),
        ⟪z, weakTest hM u φ⟫_ℝ = ∫ x in M.Ω, M.y₀ x * φ (0, x) := by
  let K := energySpace hM.isOpen_Ω M.T
  have : CompleteSpace K := (energySpace_closed hM.isOpen_Ω M.T).completeSpace_coe
  let S := terminalDomain hM.isOpen_Ω M.T
  let y₀ := hM.memLp_y₀.toLp M.y₀
  let L : Test S →ₗ[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ _ y₀).toLinearMap.comp (traceL2 hM S)
  obtain ⟨B', hB', hbound⟩ := growth_uniform_bound hM hR
  let B := B' + 1
  have hB : 0 ≤ B := by linarith
  obtain ⟨k₀, _, hk₀, hk⟩ := hM.k_bounds
  let β := min 1 k₀
  have hβ : 0 < β := lt_min zero_lt_one hk₀
  let W := exp (2 * B * M.T)
  have hW : 0 < W := exp_pos _
  let Q := W ^ 2 / β
  have hQ : 0 ≤ Q := div_nonneg (sq_nonneg _) hβ.le
  refine ⟨‖y₀‖ * (Q + 1), fun u hu => ?_⟩
  let A : Test S →ₗ[ℝ] K :=
    K.orthogonalProjectionOnto.toLinearMap.comp (weakTestMap hM u S)
  have hbu (t : ℝ) (ht : t ∈ Icc 0 M.T) : M.d (drugConcentration M.M₀ u t) + 1 ≤ B := by
    have h := (le_abs_self (M.d (drugConcentration M.M₀ u t))).trans (hbound u hu t ht)
    dsimp only [B]
    linarith
  have hA (φ : Test S) : A φ = K.orthogonalProjectionOnto (weakTest hM u φ) := by
    exact congrArg K.orthogonalProjectionOnto (weakTestMap_apply hM u φ)
  have hL (φ : Test S) : L φ = ⟪y₀, traceL2 hM S φ⟫_ℝ := rfl
  have hcont (φ : Test S) : ‖L φ‖ ≤ (‖y₀‖ * (Q + 1)) * ‖A φ‖ := by
    let z := testEnergy M.Ω M.T S (weightedTest B φ)
    let zK : K := ⟨z, testEnergy_mem_energySpace hM.isOpen_Ω M.T _⟩
    have hb := weightedTest_coercive hM u hB hbu hk₀.le (fun x hx => (hk x hx).1) φ
    have hp : ⟪zK, A φ⟫_ℝ = ⟪z, weakTest hM u φ⟫_ℝ := by
      rw [hA, inner_projection_eq]
    rw [← hp] at hb
    have hb' : β * ‖testEnergy M.Ω M.T S φ‖ ^ 2 + (1 / 2) * ‖traceL2 hM S φ‖ ^ 2 ≤
        W * ‖testEnergy M.Ω M.T S φ‖ * ‖A φ‖ := hb.trans
      ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (weightedTest_norm_le hM.isOpen_Ω hB φ) (norm_nonneg _)))
    have hy : β * ‖testEnergy M.Ω M.T S φ‖ ≤ W * ‖A φ‖ := by
      by_cases he : ‖testEnergy M.Ω M.T S φ‖ = 0
      · rw [he, mul_zero]
        exact mul_nonneg hW.le (norm_nonneg _)
      · have hpos : 0 < ‖testEnergy M.Ω M.T S φ‖ :=
          lt_of_le_of_ne (norm_nonneg _) (fun hz => he hz.symm)
        refine le_of_mul_le_mul_right ?_ hpos
        nlinarith [sq_nonneg ‖traceL2 hM S φ‖]
    have hy' := (le_div_iff₀ hβ).2 (by simpa only [mul_comm β] using hy)
    have ht : ‖traceL2 hM S φ‖ ^ 2 ≤ (Q + 1) ^ 2 * ‖A φ‖ ^ 2 := by
      have hprod := mul_le_mul_of_nonneg_left hy' (mul_nonneg hW.le (norm_nonneg (A φ)))
      have he : W * ‖A φ‖ * (W * ‖A φ‖ / β) = Q * ‖A φ‖ ^ 2 := by
        unfold Q
        ring
      rw [he] at hprod
      have hsq : 0 ≤ (Q ^ 2 + 1) * ‖A φ‖ ^ 2 := by positivity
      nlinarith [mul_nonneg hβ.le (sq_nonneg ‖testEnergy M.Ω M.T S φ‖)]
    rw [hL, Real.norm_eq_abs, mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (le_of_sq_le_sq (by rwa [mul_pow]) (by positivity)) (norm_nonneg _))
  obtain ⟨z, hzn, hz⟩ := exists_inner_eq_of_bound A L (by positivity) hcont
  refine ⟨z, z.property, hzn, fun φ => ?_⟩
  have he := hz φ
  rw [hA, inner_projection_eq, hL, traceL2_pairing] at he
  exact he

/-! ### Uniqueness of the state

Two states of the same supply have the same density. The difference `w` of two states solves the
homogeneous problem; it is tested against the time primitives `χ(t) ∫ₜᵀ χ(s) v(s, x) ds` of the
smooth Dirichlet approximants `v` of `w`, for smooth cutoffs `χ` that equal `1` on `[0, τ - ε]`
and vanish after `τ`. This bounds `∫_{(0, τ) × Ω} w²` by `4 B (τ - τ₀)` times itself whenever
`w` vanishes on `(0, τ₀) × Ω`, so `w` vanishes on time steps of length `1 / (4 B + 4)`. -/

private noncomputable def cutoff (τ ε t : ℝ) : ℝ :=
  Real.smoothTransition (t + 1) * Real.smoothTransition ((τ - t) / ε)

private theorem contDiff_cutoff (τ ε : ℝ) : ContDiff ℝ ∞ (cutoff τ ε) := by
  change ContDiff ℝ ∞ fun t => Real.smoothTransition (t + 1) * Real.smoothTransition ((τ - t) / ε)
  exact (Real.smoothTransition.contDiff.comp (f := fun t : ℝ => t + 1) (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (f := fun t : ℝ => (τ - t) / ε) (by fun_prop))

private theorem cutoff_nonneg (τ ε t : ℝ) : 0 ≤ cutoff τ ε t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem abs_cutoff_le (τ ε t : ℝ) : |cutoff τ ε t| ≤ 1 := by
  rw [abs_of_nonneg (cutoff_nonneg τ ε t)]
  calc cutoff τ ε t ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _)
        (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

private theorem cutoff_of_le {τ ε t : ℝ} (hε : 0 < ε) (ht : τ ≤ t) : cutoff τ ε t = 0 := by
  rw [cutoff, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith) hε.le), mul_zero]

private theorem cutoff_of_le_neg_one {τ ε t : ℝ} (ht : t ≤ -1) : cutoff τ ε t = 0 := by
  rw [cutoff, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private theorem cutoff_eq_one {τ ε t : ℝ} (hε : 0 < ε) (h0 : 0 ≤ t) (ht : t ≤ τ - ε) :
    cutoff τ ε t = 1 := by
  rw [cutoff, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).2 (by linarith)), one_mul]

private theorem deriv_smoothTransition_eq_zero {x : ℝ} (hx : x ∉ Ioo 0 1) :
    deriv Real.smoothTransition x = 0 := by
  rcases le_or_gt x 0 with h | h
  · apply IsLocalMin.deriv_eq_zero
    filter_upwards with y
    rw [Real.smoothTransition.zero_of_nonpos h]
    exact Real.smoothTransition.nonneg y
  · have h1 : 1 ≤ x := not_lt.1 fun h1 => hx ⟨h, h1⟩
    apply IsLocalMax.deriv_eq_zero
    filter_upwards with y
    rw [Real.smoothTransition.one_of_one_le h1]
    exact Real.smoothTransition.le_one y

private theorem exists_bound_deriv_smoothTransition :
    ∃ C, 0 ≤ C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · exact (hC x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _)
  · rw [deriv_smoothTransition_eq_zero hx, abs_zero]
    exact le_max_right _ _

private theorem deriv_cutoff {τ ε t : ℝ} (ht : 0 < t) :
    deriv (cutoff τ ε) t = -deriv Real.smoothTransition ((τ - t) / ε) / ε := by
  have he : cutoff τ ε =ᶠ[𝓝 t] fun s => Real.smoothTransition ((τ - s) / ε) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [cutoff, Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hs]), one_mul]
  rw [he.deriv_eq]
  have hd : HasDerivAt (fun s => (τ - s) / ε) (-1 / ε) t :=
    ((hasDerivAt_id' t).const_sub τ).div_const ε
  have hs := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
    ((τ - t) / ε)).hasDerivAt
  have h := (hs.comp t hd).deriv
  rw [Function.comp_def] at h
  rw [h]
  ring

private theorem abs_deriv_cutoff_le {τ ε t C : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (hC : ∀ x, |deriv Real.smoothTransition x| ≤ C) :
    |deriv (cutoff τ ε) t| ≤ C / ε * (Ioo (τ - ε) τ).indicator 1 t := by
  rw [deriv_cutoff ht]
  by_cases hm : t ∈ Ioo (τ - ε) τ
  · rw [indicator_of_mem hm, Pi.one_apply, mul_one, abs_div, abs_neg, abs_of_pos hε]
    exact div_le_div_of_nonneg_right (hC _) hε.le
  · rw [indicator_of_notMem hm, mul_zero, deriv_smoothTransition_eq_zero, neg_zero, zero_div,
      abs_zero]
    rintro ⟨h1, h2⟩
    apply hm
    constructor
    · have := (div_lt_one hε).1 h2
      linarith
    · have := (div_pos_iff_of_pos_right hε).1 h1
      linarith

private noncomputable def prim {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : ℝ → ℝ) (T : ℝ) (w : TimeSpace n → E) (p : TimeSpace n) : E :=
  ∫ s in p.1..T, χ s • w (s, p.2)

private theorem prim_eq_zero {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : ℝ → ℝ} {τ T : ℝ} (w : TimeSpace n → E) (hχ0 : ∀ s, τ ≤ s → χ s = 0) (hτT : τ ≤ T)
    {p : TimeSpace n} (hp : τ ≤ p.1) : prim χ T w p = 0 := by
  unfold prim
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : E)) fun s hs => ?_,
    intervalIntegral.integral_zero]
  simp [hχ0 s ((le_inf hp hτT).trans hs.1)]

private theorem norm_prim_le {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : ℝ → ℝ} {τ T a : ℝ} {w : TimeSpace n → E} (hχc : Continuous χ) (hw : Continuous w)
    (hχ1 : ∀ s, |χ s| ≤ 1) (hχ0 : ∀ s, τ ≤ s → χ s = 0) (hτT : τ ≤ T) {p : TimeSpace n}
    (ha : a ≤ p.1) (hp : p.1 ≤ τ) :
    ‖prim χ T w p‖ ≤ ∫ s in a..τ, ‖w (s, p.2)‖ := by
  have hc : Continuous fun s => χ s • w (s, p.2) := hχc.smul (hw.comp (by fun_prop))
  have hn : Continuous fun s => ‖w (s, p.2)‖ := (hw.comp (by fun_prop)).norm
  have hsplit : prim χ T w p = ∫ s in p.1..τ, χ s • w (s, p.2) := by
    unfold prim
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable p.1 τ)
      (hc.intervalIntegrable τ T)]
    have h0 : ∫ s in τ..T, χ s • w (s, p.2) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : E)) fun s hs => ?_,
        intervalIntegral.integral_zero]
      simp [hχ0 s ((le_inf le_rfl hτT).trans hs.1)]
    rw [h0, add_zero]
  rw [hsplit]
  calc ‖∫ s in p.1..τ, χ s • w (s, p.2)‖ ≤ ∫ s in p.1..τ, ‖χ s • w (s, p.2)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hp
    _ ≤ ∫ s in p.1..τ, ‖w (s, p.2)‖ := by
        apply intervalIntegral.integral_mono_on hp (hc.norm.intervalIntegrable _ _)
          (hn.intervalIntegrable _ _)
        intro s _
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 s)
    _ ≤ ∫ s in a..τ, ‖w (s, p.2)‖ :=
        intervalIntegral.integral_mono_interval ha hp le_rfl
          (Eventually.of_forall fun s => norm_nonneg _) (hn.intervalIntegrable _ _)

private theorem prim_eq_smul {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : ℝ → ℝ) (T : ℝ) (w : TimeSpace n → E) (p : TimeSpace n) :
    prim χ T w p = (T - p.1) • ∫ σ in (0 : ℝ)..1,
      χ ((T - p.1) * σ + p.1) • w ((T - p.1) * σ + p.1, p.2) := by
  have h := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
    (f := fun s => χ s • w (s, p.2)) (T - p.1) p.1
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at h
  exact h.symm

private theorem contDiff_prim {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : ℝ → ℝ} (T : ℝ) {w : TimeSpace n → E} (hχ : ContDiff ℝ ∞ χ) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (prim χ T w) := by
  rw [show prim χ T w = fun p => (T - p.1) • ∫ σ in (0 : ℝ)..1,
      χ ((T - p.1) * σ + p.1) • w ((T - p.1) * σ + p.1, p.2) from funext (prim_eq_smul χ T w)]
  refine (contDiff_const.sub contDiff_fst).smul ?_
  exact ContDiff.parametric_intervalIntegral (f := fun q : TimeSpace n × ℝ =>
      χ ((T - q.1.1) * q.2 + q.1.1) • w ((T - q.1.1) * q.2 + q.1.1, q.1.2))
    ((hχ.comp (by fun_prop)).smul (hw.comp (by fun_prop)))

private noncomputable def primFun {n : ℕ} (χ : ℝ → ℝ) (T : ℝ) (v : TimeSpace n → ℝ)
    (p : TimeSpace n) : ℝ :=
  χ p.1 * prim χ T v p

private theorem primFun_eq_zero_of_notMem {n : ℕ} {χ : ℝ → ℝ} {T : ℝ} {v : TimeSpace n → ℝ}
    {p : TimeSpace n} (hp : p.2 ∉ Prod.snd '' tsupport v) : primFun χ T v p = 0 := by
  have h0 (s : ℝ) : v (s, p.2) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hp ⟨_, h, rfl⟩
  simp [primFun, prim, h0]

private theorem primFun_support_subset {n : ℕ} {τ ε T : ℝ} (hε : 0 < ε)
    (v : TimeSpace n → ℝ) :
    Function.support (primFun (cutoff τ ε) T v) ⊆ Icc (-1) τ ×ˢ (Prod.snd '' tsupport v) := by
  intro p hp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_contra h
    exact hp (by simp [primFun, cutoff_of_le_neg_one (not_le.1 h).le])
  · by_contra h
    exact hp (by simp [primFun, cutoff_of_le hε (not_le.1 h).le])
  · by_contra h
    exact hp (primFun_eq_zero_of_notMem h)

private noncomputable def primTest {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω) {τ ε T : ℝ}
    (hε : 0 < ε) (hτ : τ < T) (v : Test (spatialDomain hΩ)) : Test (terminalDomain hΩ T) :=
  ⟨primFun (cutoff τ ε) T v,
    ((contDiff_cutoff τ ε).comp contDiff_fst).mul
      (contDiff_prim T (contDiff_cutoff τ ε) v.contDiff),
    HasCompactSupport.intro
      (isCompact_Icc.prod (v.hasCompactSupport.isCompact.image continuous_snd)) fun p hp =>
        Function.notMem_support.1 fun h => hp (primFun_support_subset hε v h),
    (closure_minimal (primFun_support_subset hε v) (isCompact_Icc.prod
      (v.hasCompactSupport.isCompact.image continuous_snd)).isClosed).trans fun p hp => by
        obtain ⟨⟨_, hp1⟩, ⟨q, hq, hq2⟩⟩ := hp
        refine ⟨lt_of_le_of_lt hp1 hτ, ?_⟩
        rw [← hq2]
        exact (v.tsupport_subset hq).2⟩

private theorem primTest_apply {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω) {τ ε T : ℝ}
    (hε : 0 < ε) (hτ : τ < T) (v : Test (spatialDomain hΩ)) (p : TimeSpace n) :
    primTest hΩ hε hτ v p = cutoff τ ε p.1 * prim (cutoff τ ε) T v p := rfl

private theorem timeDerivative_primTest {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {τ ε T : ℝ} (hε : 0 < ε) (hτ : τ < T) (v : Test (spatialDomain hΩ)) (p : TimeSpace n) :
    timeDerivative (primTest hΩ hε hτ v) p =
      deriv (cutoff τ ε) p.1 * prim (cutoff τ ε) T v p - cutoff τ ε p.1 ^ 2 * v p := by
  rw [timeDerivative_apply]
  have hχ := contDiff_cutoff τ ε
  have hc : Continuous fun s => cutoff τ ε s * v (s, p.2) :=
    hχ.continuous.mul (v.continuous.comp (by fun_prop))
  have h1 : HasDerivAt (cutoff τ ε) (deriv (cutoff τ ε) p.1) p.1 :=
    ((hχ.differentiable (by simp)) p.1).hasDerivAt
  have h2 : HasDerivAt (fun t => ∫ s in t..T, cutoff τ ε s * v (s, p.2))
      (-(cutoff τ ε p.1 * v (p.1, p.2))) p.1 :=
    intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he : (fun t => primTest hΩ hε hτ v (t, p.2)) =
      fun t => cutoff τ ε t * ∫ s in t..T, cutoff τ ε s * v (s, p.2) := rfl
  have h3 : HasDerivAt (fun t => cutoff τ ε t * ∫ s in t..T, cutoff τ ε s * v (s, p.2))
      (deriv (cutoff τ ε) p.1 * (∫ s in p.1..T, cutoff τ ε s * v (s, p.2)) +
        cutoff τ ε p.1 * -(cutoff τ ε p.1 * v (p.1, p.2))) p.1 := h1.mul h2
  rw [he, h3.deriv]
  simp only [prim, smul_eq_mul, Prod.mk.eta]
  ring

private theorem spatialGradient_primTest {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {τ ε T : ℝ} (hε : 0 < ε) (hτ : τ < T) (v : Test (spatialDomain hΩ)) (p : TimeSpace n) :
    spatialGradient (primTest hΩ hε hτ v) p =
      cutoff τ ε p.1 • prim (cutoff τ ε) T (spatialGradient v) p := by
  rw [spatialGradient_apply]
  let D := InnerProductSpace.toDual ℝ (Space n)
  have hχ := contDiff_cutoff τ ε
  have hsg : Continuous fun s => cutoff τ ε s • spatialGradient v (s, p.2) :=
    hχ.continuous.smul ((spatialGradient v).continuous.comp (by fun_prop))
  have hfd (s : ℝ) : HasFDerivAt (fun x => cutoff τ ε s * v (s, x))
      (D (cutoff τ ε s • spatialGradient v (s, p.2))) p.2 := by
    have hd := ((v.contDiff.differentiable (by simp)) (s, p.2)).hasFDerivAt
    have hc := hd.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) s p.2)
    have hg : D (spatialGradient v (s, p.2)) =
        (fderiv ℝ v (s, p.2)).comp (ContinuousLinearMap.inr ℝ ℝ (Space n)) := by
      rw [spatialGradient_apply, gradient, LinearIsometryEquiv.apply_symm_apply]
      exact hc.fderiv
    rw [map_smulₛₗ, conj_trivial, hg]
    exact hc.const_mul (cutoff τ ε s)
  have hF : ContDiffOn ℝ 1 (Function.uncurry fun x s => cutoff τ ε s * v (s, x))
      (univ ×ˢ uIcc p.1 T) := by
    have h : ContDiff ℝ ∞ fun q : Space n × ℝ => cutoff τ ε q.2 * v (q.2, q.1) :=
      (hχ.comp contDiff_snd).mul (v.contDiff.comp (contDiff_snd.prodMk contDiff_fst))
    exact (h.of_le (by simp)).contDiffOn
  have hI := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (x₀ := p.2) univ_mem hF
  have hI' : HasFDerivAt (fun x => ∫ s in p.1..T, cutoff τ ε s * v (s, x))
      (D (∫ s in p.1..T, cutoff τ ε s • spatialGradient v (s, p.2))) p.2 := by
    convert hI using 1
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm
      D.toContinuousLinearEquiv.toContinuousLinearMap (hsg.intervalIntegrable (μ := volume) p.1 T)
    refine hcomm.symm.trans ?_
    apply intervalIntegral.integral_congr
    intro s _
    exact ((hfd s).fderiv).symm
  have hφ : HasFDerivAt (fun x => primTest hΩ hε hτ v (p.1, x))
      (cutoff τ ε p.1 • D (∫ s in p.1..T, cutoff τ ε s • spatialGradient v (s, p.2))) p.2 :=
    hI'.const_mul (cutoff τ ε p.1)
  have hs : cutoff τ ε p.1 • D (∫ s in p.1..T, cutoff τ ε s • spatialGradient v (s, p.2)) =
      D (cutoff τ ε p.1 • prim (cutoff τ ε) T (spatialGradient v) p) := by
    rw [map_smulₛₗ, conj_trivial]
    rfl
  rw [gradient, hφ.fderiv, hs, LinearIsometryEquiv.symm_apply_apply]

private theorem restrict_prod_eq {n : ℕ} (I : Set ℝ) (Ω : Set (Space n)) :
    (volume : Measure (TimeSpace n)).restrict (I ×ˢ Ω) =
      (volume.restrict I).prod (volume.restrict Ω) := by
  change ((volume : Measure ℝ).prod (volume : Measure (Space n))).restrict (I ×ˢ Ω) = _
  rw [Measure.prod_restrict]

private theorem finite_slab {n : ℕ} {Ω : Set (Space n)} (hΩ : Bornology.IsBounded Ω)
    (a b : ℝ) : IsFiniteMeasure ((volume : Measure (TimeSpace n)).restrict (Ioo a b ×ˢ Ω)) :=
  isFiniteMeasure_restrict.2 ((Metric.isBounded_Ioo a b).prod hΩ).measure_lt_top.ne

private theorem finite_cylinder {n : ℕ} {Ω : Set (Space n)} (hΩ : Bornology.IsBounded Ω)
    (T : ℝ) : IsFiniteMeasure ((volume : Measure (TimeSpace n)).restrict (cylinder Ω T)) :=
  finite_slab hΩ 0 T

private theorem finite_domain {n : ℕ} {Ω : Set (Space n)} (hΩ : Bornology.IsBounded Ω) :
    IsFiniteMeasure ((volume : Measure (Space n)).restrict Ω) :=
  isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne

private theorem integral_slab {n : ℕ} {Ω : Set (Space n)} {a b : ℝ} {f : TimeSpace n → ℝ}
    (hf : IntegrableOn f (Ioo a b ×ˢ Ω)) :
    ∫ p in Ioo a b ×ˢ Ω, f p = ∫ x in Ω, ∫ t in Ioo a b, f (t, x) := by
  rw [IntegrableOn, restrict_prod_eq] at hf
  rw [restrict_prod_eq, integral_prod_symm _ hf]

private theorem interval_eq_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) : ∫ s in a..b, f s = ∫ s in Ioo a b, f s := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private noncomputable def mass {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (w : TimeSpace n → E) (a b : ℝ) (x : Space n) : ℝ :=
  ∫ s in a..b, ‖w (s, x)‖

private theorem continuous_mass {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {w : TimeSpace n → E} (hw : Continuous w) (a b : ℝ) : Continuous (mass w a b) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x s => ‖w (s, x)‖)
    (by exact (hw.comp (continuous_snd.prodMk continuous_fst)).norm) a b

private theorem mass_nonneg {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (w : TimeSpace n → E) {a b : ℝ} (hab : a ≤ b) (x : Space n) : 0 ≤ mass w a b x :=
  intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _

private theorem mass_le {n : ℕ} {E : Type*} [NormedAddCommGroup E] {w : TimeSpace n → E}
    (hw : Continuous w) {C : ℝ} (hC : ∀ p, ‖w p‖ ≤ C) {a b : ℝ} (hab : a ≤ b) (x : Space n) :
    mass w a b x ≤ (b - a) * C := by
  calc mass w a b x ≤ ∫ _ in a..b, C :=
        intervalIntegral.integral_mono_on hab
          (((hw.comp (by fun_prop)).norm).intervalIntegrable _ _) intervalIntegrable_const
          fun s _ => hC _
    _ = (b - a) * C := by rw [intervalIntegral.integral_const, smul_eq_mul]

private theorem mass_add {n : ℕ} {E : Type*} [NormedAddCommGroup E] {w : TimeSpace n → E}
    (hw : Continuous w) (a b c : ℝ) (x : Space n) :
    mass w a b x + mass w b c x = mass w a c x :=
  intervalIntegral.integral_add_adjacent_intervals
    (((hw.comp (by fun_prop)).norm).intervalIntegrable _ _)
    (((hw.comp (by fun_prop)).norm).intervalIntegrable _ _)

private theorem sq_intervalIntegral_le {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a ≤ b) : (∫ s in a..b, f s) ^ 2 ≤ (b - a) * ∫ s in a..b, f s ^ 2 := by
  have h : 0 ≤ ∫ s in a..b, ((b - a) * f s - ∫ s in a..b, f s) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun s _ => sq_nonneg _
  have he : ∫ s in a..b, ((b - a) * f s - ∫ s in a..b, f s) ^ 2 =
      (b - a) * ((b - a) * (∫ s in a..b, f s ^ 2) - (∫ s in a..b, f s) ^ 2) := by
    have h1 : (fun s => ((b - a) * f s - ∫ s in a..b, f s) ^ 2) = fun s =>
        (b - a) ^ 2 * f s ^ 2 - 2 * (b - a) * (∫ s in a..b, f s) * f s +
          (∫ s in a..b, f s) ^ 2 := by
      funext s
      ring
    have i1 : IntervalIntegrable (fun s => (b - a) ^ 2 * f s ^ 2) volume a b :=
      ((hf.pow 2).const_mul _).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => 2 * (b - a) * (∫ s in a..b, f s) * f s) volume a b :=
      (hf.const_mul _).intervalIntegrable _ _
    rw [h1, intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
      intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rcases hab.lt_or_eq with hlt | heq
  · rw [he] at h
    nlinarith [sub_pos.2 hlt]
  · subst heq
    simp

private theorem integral_mass_sq_le {n : ℕ} {Ω : Set (Space n)} (hΩb : Bornology.IsBounded Ω)
    {E : Type*} [NormedAddCommGroup E] {w : TimeSpace n → E} (hw : Continuous w) {C : ℝ}
    (hC : ∀ p, ‖w p‖ ≤ C) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Ω, mass w a b x ^ 2 ≤ (b - a) * ∫ p in Ioo a b ×ˢ Ω, ‖w p‖ ^ 2 := by
  have := finite_slab hΩb a b
  have hi : IntegrableOn (fun p => ‖w p‖ ^ 2) (Ioo a b ×ˢ Ω) := by
    refine Integrable.of_bound (hw.norm.pow 2).aestronglyMeasurable (C ^ 2)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC p) 2
  rw [integral_slab hi, ← integral_const_mul]
  have hi' := hi
  rw [IntegrableOn, restrict_prod_eq] at hi'
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
    (hi'.integral_prod_right.const_mul _) (Eventually.of_forall fun x => ?_)
  change (∫ s in a..b, ‖w (s, x)‖) ^ 2 ≤ (b - a) * ∫ t in Ioo a b, ‖w (t, x)‖ ^ 2
  rw [← interval_eq_Ioo hab]
  exact sq_intervalIntegral_le ((hw.comp (by fun_prop)).norm) hab

private theorem integrable_double {n : ℕ} {Ω : Set (Space n)} (hΩb : Bornology.IsBounded Ω)
    {E : Type*} [NormedAddCommGroup E] {w : TimeSpace n → E} (hw : Continuous w) {C : ℝ}
    (hC : ∀ p, ‖w p‖ ≤ C) {a b : ℝ} (hab : a ≤ b) (T : ℝ) :
    IntegrableOn (fun p : TimeSpace n => (Ioo a b).indicator 1 p.1 * (‖w p‖ * mass w a b p.2))
      (cylinder Ω T) := by
  have := finite_cylinder hΩb T
  have hm := continuous_mass hw a b
  refine Integrable.of_bound ?_ (1 * (C * ((b - a) * C))) (Eventually.of_forall fun p => ?_)
  · exact (((measurable_one.indicator measurableSet_Ioo).comp
      measurable_fst).aestronglyMeasurable).mul
        (hw.norm.mul (hm.comp continuous_snd)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_norm, abs_of_nonneg (mass_nonneg w hab _)]
    have h1 : |(Ioo a b).indicator (1 : ℝ → ℝ) p.1| ≤ 1 := by
      by_cases h : p.1 ∈ Ioo a b <;> simp [h]
    exact mul_le_mul h1 (mul_le_mul (hC p) (mass_le hw hC hab _) (mass_nonneg w hab _)
      ((norm_nonneg _).trans (hC p))) (mul_nonneg (norm_nonneg _) (mass_nonneg w hab _))
      zero_le_one

private theorem integral_double {n : ℕ} {Ω : Set (Space n)} (hΩb : Bornology.IsBounded Ω)
    {E : Type*} [NormedAddCommGroup E] {w : TimeSpace n → E} (hw : Continuous w) {C : ℝ}
    (hC : ∀ p, ‖w p‖ ≤ C) {a b T : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    ∫ p in cylinder Ω T, (Ioo a b).indicator 1 p.1 * (‖w p‖ * mass w a b p.2) =
      ∫ x in Ω, mass w a b x ^ 2 := by
  rw [cylinder, integral_slab (integrable_double hΩb hw hC hab T)]
  congr 1
  funext x
  have he (t : ℝ) : (Ioo a b).indicator 1 t * (‖w (t, x)‖ * mass w a b x) =
      (Ioo a b).indicator (fun t => ‖w (t, x)‖ * mass w a b x) t := by
    by_cases h : t ∈ Ioo a b <;> simp [h]
  simp only [he]
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 (Ioo_subset_Ioo ha hbT),
    integral_mul_const, ← interval_eq_Ioo hab]
  exact (sq (mass w a b x)).symm

private theorem integral_cylinder_mass_sq {n : ℕ} {Ω : Set (Space n)}
    (hΩb : Bornology.IsBounded Ω) {E : Type*} [NormedAddCommGroup E] {w : TimeSpace n → E}
    (hw : Continuous w) {C : ℝ} (hC : ∀ p, ‖w p‖ ≤ C) {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T) :
    ∫ p in cylinder Ω T, mass w a b p.2 ^ 2 = T * ∫ x in Ω, mass w a b x ^ 2 := by
  have := finite_cylinder hΩb T
  have hi : IntegrableOn (fun p : TimeSpace n => mass w a b p.2 ^ 2) (cylinder Ω T) := by
    refine Integrable.of_bound
      (((continuous_mass hw a b).comp continuous_snd).pow 2).aestronglyMeasurable
      (((b - a) * C) ^ 2) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (mass_nonneg w hab _) (mass_le hw hC hab _) 2
  rw [cylinder, integral_slab hi]
  simp only [setIntegral_const, Real.volume_real_Ioo_of_le hT, smul_eq_mul, sub_zero]
  rw [integral_const_mul]

private theorem inner_prim_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {χ : ℝ → ℝ} (hχ : Continuous χ) {g : ℝ → E} (hg : Continuous g) {T : ℝ} :
    0 ≤ ∫ t in (0 : ℝ)..T, χ t * ⟪g t, ∫ s in t..T, χ s • g s⟫_ℝ := by
  let W : ℝ → E := fun t => ∫ s in t..T, χ s • g s
  have hc : Continuous fun s => χ s • g s := hχ.smul hg
  have hW (t : ℝ) : HasDerivAt W (-(χ t • g t)) t :=
    intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun t => (hW t).continuousAt
  have hd (t : ℝ) : HasDerivAt (fun t => -(1 / 2) * ⟪W t, W t⟫_ℝ) (χ t * ⟪g t, W t⟫_ℝ) t := by
    have h := (HasDerivAt.inner ℝ (hW t) (hW t)).const_mul (-(1 / 2))
    convert h using 1
    simp only [inner_neg_right, inner_neg_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_comm (W t) (g t)]
    ring
  have hint : IntervalIntegrable (fun t => χ t * ⟪g t, W t⟫_ℝ) volume 0 T :=
    (hχ.mul (hg.inner hWc)).intervalIntegrable _ _
  change 0 ≤ ∫ t in (0 : ℝ)..T, χ t * ⟪g t, W t⟫_ℝ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hint]
  have hT0 : W T = 0 := intervalIntegral.integral_same
  rw [hT0, inner_zero_left]
  nlinarith [real_inner_self_nonneg (x := W 0)]

private theorem integrable_bdd_mul {n : ℕ} {Ω : Set (Space n)} (hΩb : Bornology.IsBounded Ω)
    {T : ℝ} {f g : TimeSpace n → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (cylinder Ω T)))
    {Cf : ℝ} (hfC : ∀ᵐ p ∂volume.restrict (cylinder Ω T), |f p| ≤ Cf) (hg : Continuous g)
    (hgc : HasCompactSupport g) : IntegrableOn (fun p => f p * g p) (cylinder Ω T) := by
  have := finite_cylinder hΩb T
  obtain ⟨Cg, hCg⟩ := hg.bounded_above_of_compact_support hgc
  refine Integrable.of_bound (hf.mul hg.aestronglyMeasurable) (Cf * Cg) ?_
  filter_upwards [hfC] with p hp
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hp (hCg p) (abs_nonneg _) ((abs_nonneg _).trans hp)

private theorem integral_kterm_nonneg {n : ℕ} {M : Model n} (hM : M.Hypotheses) {τ ε : ℝ}
    (hε : 0 < ε) (hτ : τ < M.T) (v : Test (spatialDomain hM.isOpen_Ω)) :
    0 ≤ ∫ p in cylinder M.Ω M.T, M.k p.2 *
      ⟪spatialGradient v p, spatialGradient (primTest hM.isOpen_Ω hε hτ v) p⟫_ℝ := by
  obtain ⟨k₀, k₁, hk₀, hk⟩ := hM.k_bounds
  have hi : IntegrableOn (fun p : TimeSpace n => M.k p.2 *
      ⟪spatialGradient v p, spatialGradient (primTest hM.isOpen_Ω hε hτ v) p⟫_ℝ)
      (cylinder M.Ω M.T) := by
    refine integrable_bdd_mul hM.isBounded_Ω (Cf := k₁)
      (hM.measurable_k.comp measurable_snd).aestronglyMeasurable ?_
      ((spatialGradient v).continuous.inner (spatialGradient _).continuous)
      ((spatialGradient v).hasCompactSupport.mono fun p hp h => hp (by simp [h]))
    filter_upwards [ae_cylinder hM.isOpen_Ω M.T] with p hp
    exact abs_le.2 ⟨by linarith [(hk p.2 hp.2).1, (hk p.2 hp.2).2], (hk p.2 hp.2).2⟩
  rw [cylinder, integral_slab hi]
  refine setIntegral_nonneg hM.isOpen_Ω.measurableSet fun x hx => ?_
  simp only [spatialGradient_primTest, real_inner_smul_right]
  rw [integral_const_mul]
  refine mul_nonneg (hk₀.le.trans (hk x hx).1) ?_
  rw [← interval_eq_Ioo hM.T_pos.le]
  exact inner_prim_nonneg (contDiff_cutoff τ ε).continuous
    ((spatialGradient v).continuous.comp (by fun_prop))

private theorem main_ineq {n : ℕ} {M : Model n} (hM : M.Hypotheses) (u : Supply M.T)
    {B C : ℝ} (hB0 : 0 ≤ B) (hB : ∀ t ∈ Icc 0 M.T, |M.d (drugConcentration M.M₀ u t)| ≤ B)
    (hC0 : 0 ≤ C) (hC : ∀ x, |deriv Real.smoothTransition x| ≤ C)
    {τ₀ τ ε : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ₀τ : τ₀ ≤ τ) (hτ : τ < M.T) (hε : 0 < ε) (hετ : ε ≤ τ)
    (v : Test (spatialDomain hM.isOpen_Ω)) :
    ∫ p in Ioo 0 (τ - ε) ×ˢ M.Ω, v p ^ 2 ≤
      ⟪testEnergy M.Ω M.T _ v, weakTest hM u (primTest hM.isOpen_Ω hε hτ v)⟫_ℝ +
        C * (∫ p in Ioo (τ - ε) τ ×ˢ M.Ω, v p ^ 2) +
        B * (2 * τ₀ * (∫ p in Ioo 0 τ₀ ×ˢ M.Ω, v p ^ 2) +
          2 * (τ - τ₀) * ∫ p in Ioo τ₀ τ ×ˢ M.Ω, v p ^ 2) := by
  have hΩb := hM.isBounded_Ω
  have hχ := contDiff_cutoff τ ε
  have hχ0 : ∀ s, τ ≤ s → cutoff τ ε s = 0 := fun s hs => cutoff_of_le hε hs
  have hvc := v.continuous
  have hCε : 0 ≤ C / ε := div_nonneg hC0 hε.le
  obtain ⟨Cv, hCv⟩ := hvc.bounded_above_of_compact_support v.hasCompactSupport
  have := finite_cylinder hΩb M.T
  let φ := primTest hM.isOpen_Ω hε hτ v
  let Pv := prim (cutoff τ ε) M.T v
  let A : TimeSpace n → ℝ := fun p => cutoff τ ε p.1 ^ 2 * v p ^ 2
  let B1 : TimeSpace n → ℝ := fun p => deriv (cutoff τ ε) p.1 * v p * Pv p
  let B2 : TimeSpace n → ℝ := fun p => M.d (drugConcentration M.M₀ u p.1) * (v p * φ p)
  let K : TimeSpace n → ℝ := fun p => M.k p.2 * ⟪spatialGradient v p, spatialGradient φ p⟫_ℝ
  have hpair : ⟪testEnergy M.Ω M.T _ v, weakTest hM u φ⟫_ℝ =
      ∫ p in cylinder M.Ω M.T, (A p - (B1 p + B2 p) + K p) := by
    rw [weakTest_eq_integral]
    apply integral_congr_ae
    filter_upwards [testEnergy_fst_ae (Ω := M.Ω) (T := M.T) v,
      testEnergy_snd_ae (Ω := M.Ω) (T := M.T) v] with p h1 h2
    rw [h1, h2, ← timeDerivative_apply φ p, ← spatialGradient_apply φ p,
      timeDerivative_primTest]
    simp only [A, B1, B2, K, Pv]
    ring
  have hA : IntegrableOn A (cylinder M.Ω M.T) := by
    refine Integrable.of_bound (((hχ.continuous.comp continuous_fst).pow 2).mul
      (hvc.pow 2)).aestronglyMeasurable (1 * Cv ^ 2) (Eventually.of_forall fun p => ?_)
    simp only [A, Real.norm_eq_abs, abs_mul, abs_pow]
    have h1 : |cutoff τ ε p.1| ^ 2 ≤ 1 := by
      have := abs_cutoff_le τ ε p.1
      nlinarith [abs_nonneg (cutoff τ ε p.1)]
    exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) (hCv p) 2) (by positivity) zero_le_one
  have hB1 : IntegrableOn B1 (cylinder M.Ω M.T) := by
    have hcont : Continuous B1 := (((hχ.continuous_deriv (by simp)).comp continuous_fst).mul
      hvc).mul (contDiff_prim M.T hχ v.contDiff).continuous
    have hsupp : HasCompactSupport B1 :=
      (v.hasCompactSupport.mul_left (f := fun p => deriv (cutoff τ ε) p.1)).mul_right (f' := Pv)
    exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
  have hB2 : IntegrableOn B2 (cylinder M.Ω M.T) := by
    refine integrable_bdd_mul hΩb (Cf := B)
      ((continuousOn_growth_cylinder hM u).aestronglyMeasurable
        (measurableSet_Ioo.prod hM.isOpen_Ω.measurableSet)) ?_ (hvc.mul φ.continuous)
      v.hasCompactSupport.mul_right
    filter_upwards [ae_cylinder hM.isOpen_Ω M.T] with p hp
    exact hB p.1 (Ioo_subset_Icc_self hp.1)
  have hK : IntegrableOn K (cylinder M.Ω M.T) := by
    obtain ⟨k₀, k₁, hk₀, hk⟩ := hM.k_bounds
    refine integrable_bdd_mul hΩb (Cf := k₁)
      (hM.measurable_k.comp measurable_snd).aestronglyMeasurable ?_
      ((spatialGradient v).continuous.inner (spatialGradient φ).continuous)
      ((spatialGradient v).hasCompactSupport.mono fun p hp h => hp (by simp [h]))
    filter_upwards [ae_cylinder hM.isOpen_Ω M.T] with p hp
    exact abs_le.2 ⟨by linarith [(hk p.2 hp.2).1, (hk p.2 hp.2).2], (hk p.2 hp.2).2⟩
  have hsplit : ∫ p in cylinder M.Ω M.T, (A p - (B1 p + B2 p) + K p) =
      (∫ p in cylinder M.Ω M.T, A p) - (∫ p in cylinder M.Ω M.T, (B1 p + B2 p)) +
        ∫ p in cylinder M.Ω M.T, K p := by
    have i1 : IntegrableOn (fun p => A p - (B1 p + B2 p)) (cylinder M.Ω M.T) := hA.sub (hB1.add hB2)
    have i2 : IntegrableOn (fun p => B1 p + B2 p) (cylinder M.Ω M.T) := hB1.add hB2
    rw [integral_add i1 hK, integral_sub hA i2]
  have hKnn : 0 ≤ ∫ p in cylinder M.Ω M.T, K p := integral_kterm_nonneg hM hε hτ v
  have hL : ∫ p in Ioo 0 (τ - ε) ×ˢ M.Ω, v p ^ 2 ≤ ∫ p in cylinder M.Ω M.T, A p := by
    calc ∫ p in Ioo 0 (τ - ε) ×ˢ M.Ω, v p ^ 2 = ∫ p in Ioo 0 (τ - ε) ×ˢ M.Ω, A p := by
          refine setIntegral_congr_fun (measurableSet_Ioo.prod hM.isOpen_Ω.measurableSet)
            fun p hp => ?_
          simp only [A, cutoff_eq_one hε hp.1.1.le hp.1.2.le, one_pow, one_mul]
      _ ≤ ∫ p in cylinder M.Ω M.T, A p :=
          setIntegral_mono_set hA (Eventually.of_forall fun p =>
            mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (Eventually.of_forall fun _ hx =>
              Set.prod_mono (Ioo_subset_Ioo le_rfl (by linarith)) Subset.rfl hx)
  let G1 : TimeSpace n → ℝ := fun p =>
    (Ioo (τ - ε) τ).indicator 1 p.1 * (‖v p‖ * mass v (τ - ε) τ p.2)
  let G2 : TimeSpace n → ℝ := fun p => (Ioo 0 τ).indicator 1 p.1 * (‖v p‖ * mass v 0 τ p.2)
  have hG1 : IntegrableOn G1 (cylinder M.Ω M.T) :=
    integrable_double hΩb hvc hCv (show τ - ε ≤ τ by linarith) M.T
  have hG2 : IntegrableOn G2 (cylinder M.Ω M.T) :=
    integrable_double hΩb hvc hCv (show (0 : ℝ) ≤ τ by linarith) M.T
  have hpt : ∀ᵐ p ∂volume.restrict (cylinder M.Ω M.T),
      B1 p + B2 p ≤ C / ε * G1 p + B * G2 p := by
    filter_upwards [ae_cylinder hM.isOpen_Ω M.T] with p hp
    have hG1nn : 0 ≤ G1 p := mul_nonneg (by by_cases h : p.1 ∈ Ioo (τ - ε) τ <;> simp [h])
      (mul_nonneg (norm_nonneg _) (mass_nonneg v (by linarith) _))
    have hG2nn : 0 ≤ G2 p := mul_nonneg (by by_cases h : p.1 ∈ Ioo 0 τ <;> simp [h])
      (mul_nonneg (norm_nonneg _) (mass_nonneg v (by linarith) _))
    have hφp : φ p = cutoff τ ε p.1 * Pv p := rfl
    rcases le_or_gt τ p.1 with hτp | hτp
    · have h0 : Pv p = 0 := prim_eq_zero (v : TimeSpace n → ℝ) hχ0 hτ.le hτp
      simp only [B1, B2, hφp, h0, mul_zero, add_zero]
      exact add_nonneg (mul_nonneg hCε hG1nn) (mul_nonneg hB0 hG2nn)
    · have hP2 : |Pv p| ≤ mass v 0 τ p.2 :=
        norm_prim_le hχ.continuous hvc (abs_cutoff_le τ ε) hχ0 hτ.le hp.1.1.le hτp.le
      have hc : |M.d (drugConcentration M.M₀ u p.1)| ≤ B := hB p.1 (Ioo_subset_Icc_self hp.1)
      have hG2e : G2 p = |v p| * mass v 0 τ p.2 := by
        simp [G2, indicator_of_mem (show p.1 ∈ Ioo 0 τ from ⟨hp.1.1, hτp⟩)]
      have hb2 : |B2 p| ≤ B * G2 p := by
        rw [hG2e]
        simp only [B2, hφp, abs_mul]
        calc |M.d (drugConcentration M.M₀ u p.1)| * (|v p| * (|cutoff τ ε p.1| * |Pv p|))
            ≤ B * (|v p| * (1 * mass v 0 τ p.2)) :=
              mul_le_mul hc (mul_le_mul_of_nonneg_left (mul_le_mul (abs_cutoff_le τ ε p.1) hP2
                (abs_nonneg _) zero_le_one) (abs_nonneg _)) (by positivity) hB0
          _ = B * (|v p| * mass v 0 τ p.2) := by ring
      have hb1 : |B1 p| ≤ C / ε * G1 p := by
        have hd := abs_deriv_cutoff_le (τ := τ) hε hp.1.1 hC
        by_cases hm : p.1 ∈ Ioo (τ - ε) τ
        · have hP1 : |Pv p| ≤ mass v (τ - ε) τ p.2 :=
            norm_prim_le hχ.continuous hvc (abs_cutoff_le τ ε) hχ0 hτ.le hm.1.le hτp.le
          rw [indicator_of_mem hm, Pi.one_apply, mul_one] at hd
          have hG1e : G1 p = |v p| * mass v (τ - ε) τ p.2 := by simp [G1, indicator_of_mem hm]
          rw [hG1e]
          simp only [B1, abs_mul]
          calc |deriv (cutoff τ ε) p.1| * |v p| * |Pv p| ≤ C / ε * |v p| * mass v (τ - ε) τ p.2 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hd (abs_nonneg _)) hP1 (abs_nonneg _)
                  (mul_nonneg hCε (abs_nonneg _))
            _ = C / ε * (|v p| * mass v (τ - ε) τ p.2) := by ring
        · rw [indicator_of_notMem hm, mul_zero] at hd
          have h0 : deriv (cutoff τ ε) p.1 = 0 := abs_nonpos_iff.1 hd
          simp only [B1, h0, zero_mul, abs_zero]
          exact mul_nonneg hCε hG1nn
      calc B1 p + B2 p ≤ |B1 p| + |B2 p| := add_le_add (le_abs_self _) (le_abs_self _)
        _ ≤ C / ε * G1 p + B * G2 p := add_le_add hb1 hb2
  have j1 : IntegrableOn (fun p => B1 p + B2 p) (cylinder M.Ω M.T) := hB1.add hB2
  have j2 : IntegrableOn (fun p => C / ε * G1 p + B * G2 p) (cylinder M.Ω M.T) :=
    (hG1.const_mul _).add (hG2.const_mul _)
  have h1 := integral_mono_ae j1 j2 hpt
  rw [integral_add (hG1.const_mul _) (hG2.const_mul _), integral_const_mul,
    integral_const_mul] at h1
  simp only [G1, G2] at h1
  rw [integral_double (a := τ - ε) (b := τ) hΩb hvc hCv (by linarith) (by linarith) hτ.le,
    integral_double (a := 0) (b := τ) hΩb hvc hCv le_rfl (by linarith) hτ.le] at h1
  have hm1 := integral_mass_sq_le hΩb hvc hCv (show τ - ε ≤ τ by linarith)
  have hm3 := integral_mass_sq_le hΩb hvc hCv hτ₀
  have hm4 := integral_mass_sq_le hΩb hvc hCv hτ₀τ
  simp only [Real.norm_eq_abs, sq_abs, sub_sub_cancel, sub_zero] at hm1 hm3 hm4
  have hm2 : ∫ x in M.Ω, mass v 0 τ x ^ 2 ≤
      2 * (∫ x in M.Ω, mass v 0 τ₀ x ^ 2) + 2 * ∫ x in M.Ω, mass v τ₀ τ x ^ 2 := by
    have := finite_domain hΩb
    have hint (a b : ℝ) (hab : a ≤ b) :
        Integrable (fun x => mass v a b x ^ 2) (volume.restrict M.Ω) := by
      refine Integrable.of_bound ((continuous_mass hvc a b).pow 2).aestronglyMeasurable
        (((b - a) * Cv) ^ 2) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (mass_nonneg v hab _) (mass_le hvc hCv hab _) 2
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint 0 τ₀ hτ₀).const_mul 2) ((hint τ₀ τ hτ₀τ).const_mul 2)]
    refine integral_mono (hint 0 τ (by linarith))
      (((hint 0 τ₀ hτ₀).const_mul 2).add ((hint τ₀ τ hτ₀τ).const_mul 2)) fun x => ?_
    rw [← mass_add hvc 0 τ₀ τ x]
    nlinarith [sq_nonneg (mass v 0 τ₀ x - mass v τ₀ τ x)]
  have hX1 := mul_le_mul_of_nonneg_left hm1 hCε
  have hX2 := mul_le_mul_of_nonneg_left (hm2.trans (add_le_add
    (mul_le_mul_of_nonneg_left hm3 zero_le_two) (mul_le_mul_of_nonneg_left hm4 zero_le_two))) hB0
  have hCe : C / ε * (ε * ∫ p in Ioo (τ - ε) τ ×ˢ M.Ω, v p ^ 2) =
      C * ∫ p in Ioo (τ - ε) τ ×ˢ M.Ω, v p ^ 2 := by
    field_simp
  rw [hpair, hsplit]
  nlinarith

private theorem norm_weakTest_primTest_le {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    (u : Supply M.T) {B C k₁ : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ Icc 0 M.T, |M.d (drugConcentration M.M₀ u t)| ≤ B)
    (hC0 : 0 ≤ C) (hC : ∀ x, |deriv Real.smoothTransition x| ≤ C)
    (hk : ∀ x ∈ M.Ω, |M.k x| ≤ k₁) {τ ε : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ < M.T) (hε : 0 < ε)
    (v : Test (spatialDomain hM.isOpen_Ω)) :
    ‖weakTest hM u (primTest hM.isOpen_Ω hε hτ v)‖ ^ 2 ≤
      (2 + 2 * (C / ε + B) ^ 2 * M.T ^ 2 + k₁ ^ 2 * M.T ^ 2) *
        ‖testEnergy M.Ω M.T _ v‖ ^ 2 := by
  have hΩb := hM.isBounded_Ω
  have hT := hM.T_pos.le
  have hχ := contDiff_cutoff τ ε
  have hχ0 : ∀ s, τ ≤ s → cutoff τ ε s = 0 := fun s hs => cutoff_of_le hε hs
  have hCε : 0 ≤ C / ε := div_nonneg hC0 hε.le
  have := finite_cylinder hΩb M.T
  have hvc := v.continuous
  have hgc := (spatialGradient v).continuous
  obtain ⟨Cv, hCv⟩ := hvc.bounded_above_of_compact_support v.hasCompactSupport
  obtain ⟨Cg, hCg⟩ := hgc.bounded_above_of_compact_support (spatialGradient v).hasCompactSupport
  let φ := primTest hM.isOpen_Ω hε hτ v
  rw [WithLp.prod_norm_sq_eq_of_L2, testEnergy_norm_sq]
  change ‖((test_memLp (timeDerivative φ)).neg.sub (memLp_reaction hM u φ)).toLp _‖ ^ 2 +
    ‖(memLp_weightedGradient hM φ).toLp _‖ ^ 2 ≤ _
  rw [norm_sq_eq_integral, norm_sq_eq_integral]
  have hvi : IntegrableOn (fun p => v p ^ 2) (cylinder M.Ω M.T) :=
    (test_memLp (μ := volume.restrict (cylinder M.Ω M.T)) v).integrable_sq
  have hgi : IntegrableOn (fun p => ‖spatialGradient v p‖ ^ 2) (cylinder M.Ω M.T) :=
    (memLp_two_iff_integrable_sq_norm hgc.aestronglyMeasurable).1
      (test_memLp (μ := volume.restrict (cylinder M.Ω M.T)) (spatialGradient v))
  have hmiv : IntegrableOn (fun p : TimeSpace n => mass v 0 τ p.2 ^ 2) (cylinder M.Ω M.T) := by
    refine Integrable.of_bound
      (((continuous_mass hvc 0 τ).comp continuous_snd).pow 2).aestronglyMeasurable
      (((τ - 0) * Cv) ^ 2) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (mass_nonneg _ hτ0 _) (mass_le hvc hCv hτ0 _) 2
  have hmig : IntegrableOn (fun p : TimeSpace n => mass (spatialGradient v) 0 τ p.2 ^ 2)
      (cylinder M.Ω M.T) := by
    refine Integrable.of_bound
      (((continuous_mass hgc 0 τ).comp continuous_snd).pow 2).aestronglyMeasurable
      (((τ - 0) * Cg) ^ 2) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (mass_nonneg _ hτ0 _) (mass_le hgc hCg hτ0 _) 2
  have hsub : Ioo 0 τ ×ˢ M.Ω ⊆ cylinder M.Ω M.T :=
    Set.prod_mono (Ioo_subset_Ioo le_rfl hτ.le) Subset.rfl
  have hmv : ∫ p in cylinder M.Ω M.T, mass v 0 τ p.2 ^ 2 ≤
      M.T ^ 2 * ∫ p in cylinder M.Ω M.T, v p ^ 2 := by
    rw [integral_cylinder_mass_sq hΩb hvc hCv hτ0 hT]
    have h1 := integral_mass_sq_le hΩb hvc hCv hτ0
    simp only [Real.norm_eq_abs, sq_abs, sub_zero] at h1
    have h2 : ∫ p in Ioo 0 τ ×ˢ M.Ω, v p ^ 2 ≤ ∫ p in cylinder M.Ω M.T, v p ^ 2 :=
      setIntegral_mono_set hvi (Eventually.of_forall fun p => sq_nonneg _)
        (Eventually.of_forall fun _ hx => hsub hx)
    have h3 : 0 ≤ ∫ p in Ioo 0 τ ×ˢ M.Ω, v p ^ 2 := integral_nonneg fun p => sq_nonneg _
    calc M.T * ∫ x in M.Ω, mass v 0 τ x ^ 2
        ≤ M.T * (τ * ∫ p in Ioo 0 τ ×ˢ M.Ω, v p ^ 2) := mul_le_mul_of_nonneg_left h1 hT
      _ ≤ M.T * (M.T * ∫ p in cylinder M.Ω M.T, v p ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hτ.le h2 h3 hT) hT
      _ = M.T ^ 2 * ∫ p in cylinder M.Ω M.T, v p ^ 2 := by ring
  have hmg : ∫ p in cylinder M.Ω M.T, mass (spatialGradient v) 0 τ p.2 ^ 2 ≤
      M.T ^ 2 * ∫ p in cylinder M.Ω M.T, ‖spatialGradient v p‖ ^ 2 := by
    rw [integral_cylinder_mass_sq hΩb hgc hCg hτ0 hT]
    have h1 := integral_mass_sq_le hΩb hgc hCg hτ0
    simp only [sub_zero] at h1
    have h2 : ∫ p in Ioo 0 τ ×ˢ M.Ω, ‖spatialGradient v p‖ ^ 2 ≤
        ∫ p in cylinder M.Ω M.T, ‖spatialGradient v p‖ ^ 2 :=
      setIntegral_mono_set hgi (Eventually.of_forall fun p => sq_nonneg _)
        (Eventually.of_forall fun _ hx => hsub hx)
    have h3 : 0 ≤ ∫ p in Ioo 0 τ ×ˢ M.Ω, ‖spatialGradient v p‖ ^ 2 :=
      integral_nonneg fun p => sq_nonneg _
    calc M.T * ∫ x in M.Ω, mass (spatialGradient v) 0 τ x ^ 2
        ≤ M.T * (τ * ∫ p in Ioo 0 τ ×ˢ M.Ω, ‖spatialGradient v p‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hT
      _ ≤ M.T * (M.T * ∫ p in cylinder M.Ω M.T, ‖spatialGradient v p‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hτ.le h2 h3 hT) hT
      _ = M.T ^ 2 * ∫ p in cylinder M.Ω M.T, ‖spatialGradient v p‖ ^ 2 := by ring
  have hp1 : ∀ᵐ p ∂volume.restrict (cylinder M.Ω M.T),
      ‖((-⇑(timeDerivative φ)) - fun p => M.d (drugConcentration M.M₀ u p.1) * φ p) p‖ ^ 2 ≤
        2 * v p ^ 2 + 2 * (C / ε + B) ^ 2 * mass v 0 τ p.2 ^ 2 := by
    filter_upwards [ae_cylinder hM.isOpen_Ω M.T] with p hp
    have hval : ((-⇑(timeDerivative φ)) - fun p => M.d (drugConcentration M.M₀ u p.1) * φ p) p =
        cutoff τ ε p.1 ^ 2 * v p -
          (deriv (cutoff τ ε) p.1 + M.d (drugConcentration M.M₀ u p.1) * cutoff τ ε p.1) *
            prim (cutoff τ ε) M.T v p := by
      simp only [Pi.sub_apply, Pi.neg_apply]
      rw [timeDerivative_primTest, primTest_apply]
      ring
    rw [hval, Real.norm_eq_abs, sq_abs]
    have hm0 := mass_nonneg v hτ0 p.2
    have ha : |cutoff τ ε p.1 ^ 2 * v p| ≤ |v p| := by
      rw [abs_mul, abs_pow]
      have := abs_cutoff_le τ ε p.1
      have h1 : |cutoff τ ε p.1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (cutoff τ ε p.1)]
      nlinarith [abs_nonneg (v p)]
    have hb : |(deriv (cutoff τ ε) p.1 + M.d (drugConcentration M.M₀ u p.1) * cutoff τ ε p.1) *
        prim (cutoff τ ε) M.T v p| ≤ (C / ε + B) * mass v 0 τ p.2 := by
      rcases le_or_gt τ p.1 with hτp | hτp
      · rw [show prim (cutoff τ ε) M.T v p = 0 from
          prim_eq_zero (v : TimeSpace n → ℝ) hχ0 hτ.le hτp, mul_zero,
          abs_zero]
        exact mul_nonneg (add_nonneg hCε hB0) hm0
      · have hP : |prim (cutoff τ ε) M.T v p| ≤ mass v 0 τ p.2 :=
          norm_prim_le hχ.continuous hvc (abs_cutoff_le τ ε) hχ0 hτ.le hp.1.1.le hτp.le
        have hd := abs_deriv_cutoff_le (τ := τ) hε hp.1.1 hC
        have hd' : |deriv (cutoff τ ε) p.1| ≤ C / ε := hd.trans (by
          by_cases h : p.1 ∈ Ioo (τ - ε) τ <;> simp [h, hCε])
        have hc := hB p.1 (Ioo_subset_Icc_self hp.1)
        have hcχ : |M.d (drugConcentration M.M₀ u p.1) * cutoff τ ε p.1| ≤ B := by
          rw [abs_mul]
          have := abs_cutoff_le τ ε p.1
          nlinarith [abs_nonneg (M.d (drugConcentration M.M₀ u p.1)),
            abs_nonneg (cutoff τ ε p.1)]
        rw [abs_mul]
        exact mul_le_mul ((abs_add_le _ _).trans (add_le_add hd' hcχ)) hP (abs_nonneg _)
          (add_nonneg hCε hB0)
    have ha2 : (cutoff τ ε p.1 ^ 2 * v p) ^ 2 ≤ v p ^ 2 := by
      rw [← sq_abs (cutoff τ ε p.1 ^ 2 * v p), ← sq_abs (v p)]
      exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hb2 : ((deriv (cutoff τ ε) p.1 + M.d (drugConcentration M.M₀ u p.1) * cutoff τ ε p.1) *
        prim (cutoff τ ε) M.T v p) ^ 2 ≤ (C / ε + B) ^ 2 * mass v 0 τ p.2 ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    nlinarith [sq_nonneg (cutoff τ ε p.1 ^ 2 * v p +
      (deriv (cutoff τ ε) p.1 + M.d (drugConcentration M.M₀ u p.1) * cutoff τ ε p.1) *
        prim (cutoff τ ε) M.T v p)]
  have hp2 : ∀ᵐ p ∂volume.restrict (cylinder M.Ω M.T),
      ‖(fun p => M.k p.2 • spatialGradient φ p) p‖ ^ 2 ≤
        k₁ ^ 2 * mass (spatialGradient v) 0 τ p.2 ^ 2 := by
    filter_upwards [ae_cylinder hM.isOpen_Ω M.T] with p hp
    have hk1 := hk p.2 hp.2
    have hm0 := mass_nonneg (spatialGradient v) hτ0 p.2
    have hP : ‖prim (cutoff τ ε) M.T (spatialGradient v) p‖ ≤ mass (spatialGradient v) 0 τ p.2 := by
      rcases le_or_gt τ p.1 with hτp | hτp
      · rw [show prim (cutoff τ ε) M.T (spatialGradient v) p = 0 from
          prim_eq_zero _ hχ0 hτ.le hτp, norm_zero]
        exact hm0
      · exact norm_prim_le hχ.continuous hgc (abs_cutoff_le τ ε) hχ0 hτ.le hp.1.1.le hτp.le
    have hn : ‖M.k p.2 • spatialGradient φ p‖ ≤ k₁ * mass (spatialGradient v) 0 τ p.2 := by
      rw [spatialGradient_primTest, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |M.k p.2| * (|cutoff τ ε p.1| * ‖prim (cutoff τ ε) M.T (spatialGradient v) p‖)
          ≤ k₁ * (1 * mass (spatialGradient v) 0 τ p.2) :=
            mul_le_mul hk1 (mul_le_mul (abs_cutoff_le τ ε p.1) hP (norm_nonneg _) zero_le_one)
              (by positivity) ((abs_nonneg _).trans hk1)
        _ = k₁ * mass (spatialGradient v) 0 τ p.2 := by ring
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  have j1 : IntegrableOn (fun p : TimeSpace n => 2 * v p ^ 2 +
      2 * (C / ε + B) ^ 2 * mass v 0 τ p.2 ^ 2) (cylinder M.Ω M.T) :=
    (hvi.const_mul 2).add (hmiv.const_mul _)
  have hI1 := integral_mono_of_nonneg (Eventually.of_forall fun p => sq_nonneg _) j1 hp1
  have hI2 := integral_mono_of_nonneg (Eventually.of_forall fun p => sq_nonneg _)
    (hmig.const_mul (k₁ ^ 2)) hp2
  rw [integral_add (hvi.const_mul 2) (hmiv.const_mul _), integral_const_mul,
    integral_const_mul] at hI1
  rw [integral_const_mul] at hI2
  rw [integral_add hvi hgi]
  have hX : 0 ≤ ∫ p in cylinder M.Ω M.T, v p ^ 2 := integral_nonneg fun p => sq_nonneg _
  have hY : 0 ≤ ∫ p in cylinder M.Ω M.T, ‖spatialGradient v p‖ ^ 2 :=
    integral_nonneg fun p => sq_nonneg _
  have e1 := mul_le_mul_of_nonneg_left hmv (by positivity : (0 : ℝ) ≤ 2 * (C / ε + B) ^ 2)
  have e2 := mul_le_mul_of_nonneg_left hmg (sq_nonneg k₁)
  have f1 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 + 2 * (C / ε + B) ^ 2 * M.T ^ 2) hY
  have f2 := mul_nonneg (by positivity : (0 : ℝ) ≤ k₁ ^ 2 * M.T ^ 2) hX
  linarith

private theorem slab_tendsto {n : ℕ} {Ω : Set (Space n)} {T : ℝ}
    {S : TopologicalSpace.Opens (TimeSpace n)} {v : ℕ → Test S} {w : EnergyL2 Ω T}
    (hlim : Tendsto (fun m => testEnergy Ω T S (v m)) atTop (𝓝 w)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ T) :
    Tendsto (fun m => ∫ p in Ioo a b ×ˢ Ω, v m p ^ 2) atTop
      (𝓝 (∫ p in Ioo a b ×ˢ Ω, w.fst p ^ 2)) := by
  let ν := (volume : Measure (TimeSpace n)).restrict (Ioo a b ×ˢ Ω)
  have hsub : Ioo a b ×ˢ Ω ⊆ cylinder Ω T := Set.prod_mono (Ioo_subset_Ioo ha hb) Subset.rfl
  have hν : ν ≤ volume.restrict (cylinder Ω T) := Measure.restrict_mono hsub le_rfl
  have hy : MemLp w.fst 2 ν := (Lp.memLp w.fst).mono_measure hν
  have hf (m : ℕ) : MemLp (v m) 2 ν :=
    (test_memLp (μ := volume) (v m)).mono_measure Measure.restrict_le_self
  have hd (m : ℕ) : dist ((hf m).toLp _) (hy.toLp _) ≤ dist (testEnergy Ω T S (v m)) w := by
    have hsq : dist ((hf m).toLp _) (hy.toLp _) ^ 2 ≤ dist (testEnergy Ω T S (v m)) w ^ 2 := by
      rw [dist_testEnergy_sq, dist_eq_norm, ← MemLp.toLp_sub, norm_sq_eq_integral]
      have hi : Integrable (fun p => (v m p - w.fst p) ^ 2) (volume.restrict (cylinder Ω T)) :=
        ((test_memLp (v m)).sub (Lp.memLp w.fst)).integrable_sq
      have hj : Integrable (fun p => ‖spatialGradient (v m) p - w.snd p‖ ^ 2)
          (volume.restrict (cylinder Ω T)) :=
        (memLp_two_iff_integrable_sq_norm ((test_memLp (spatialGradient (v m))).sub
          (Lp.memLp w.snd)).aestronglyMeasurable).1
            ((test_memLp (spatialGradient (v m))).sub (Lp.memLp w.snd))
      calc ∫ p, ‖(⇑(v m) - ⇑w.fst) p‖ ^ 2 ∂ν = ∫ p, (v m p - w.fst p) ^ 2 ∂ν := by
            simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs]
        _ ≤ ∫ p in cylinder Ω T, (v m p - w.fst p) ^ 2 :=
            integral_mono_measure hν (Eventually.of_forall fun p => sq_nonneg _) hi
        _ ≤ ∫ p in cylinder Ω T, ((v m p - w.fst p) ^ 2 +
              ‖spatialGradient (v m) p - w.snd p‖ ^ 2) :=
            integral_mono hi (hi.add hj) fun p => le_add_of_nonneg_right (sq_nonneg _)
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).1 hsq
  have hconv : Tendsto (fun m => (hf m).toLp _) atTop (𝓝 (hy.toLp _)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) hd
      (tendsto_iff_dist_tendsto_zero.1 hlim))
  have hn := (hconv.norm).pow 2
  simp only [norm_sq_eq_integral, Real.norm_eq_abs, sq_abs] at hn
  exact hn

private theorem exists_lt_sub_div {τ t : ℝ} (ht : t < τ) :
    ∃ k : ℕ, t < τ - τ / (k + 2) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (τ / (τ - t))
  have hpos : 0 < τ - t := sub_pos.2 ht
  have h1 : τ < k * (τ - t) := (div_lt_iff₀ hpos).1 hk
  have h2 : τ / (k + 2) < τ - t := (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  exact ⟨k, by linarith⟩

private theorem sub_div_mono {τ : ℝ} (hτ : 0 ≤ τ) : Monotone fun k : ℕ => τ - τ / (k + 2) := by
  intro k l hkl
  have : τ / (l + 2) ≤ τ / (k + 2) :=
    div_le_div_of_nonneg_left hτ (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 2)
  simp only
  linarith

private theorem tendsto_slab_left {n : ℕ} {Ω : Set (Space n)} (hΩ : MeasurableSet Ω)
    {f : TimeSpace n → ℝ} {τ : ℝ} (hτ : 0 < τ) (hf : IntegrableOn f (Ioo 0 τ ×ˢ Ω)) :
    Tendsto (fun k : ℕ => ∫ p in Ioo 0 (τ - τ / (k + 2)) ×ˢ Ω, f p) atTop
      (𝓝 (∫ p in Ioo 0 τ ×ˢ Ω, f p)) := by
  have hU : ⋃ k : ℕ, Ioo 0 (τ - τ / (k + 2)) ×ˢ Ω = Ioo 0 τ ×ˢ Ω := by
    ext ⟨t, x⟩
    simp only [mem_iUnion, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨k, ⟨h0, h1⟩, hx⟩
      exact ⟨⟨h0, by linarith [show 0 < τ / (k + 2) by positivity]⟩, hx⟩
    · rintro ⟨⟨h0, h1⟩, hx⟩
      obtain ⟨k, hk⟩ := exists_lt_sub_div h1
      exact ⟨k, ⟨h0, hk⟩, hx⟩
  have hmono : Monotone fun k : ℕ => Ioo 0 (τ - τ / (k + 2)) ×ˢ Ω := fun k l hkl =>
    Set.prod_mono (Ioo_subset_Ioo le_rfl (sub_div_mono hτ.le hkl)) Subset.rfl
  have h := tendsto_setIntegral_of_monotone (μ := volume) (f := f)
    (fun k => measurableSet_Ioo.prod hΩ) hmono (by rw [hU]; exact hf)
  rwa [hU] at h

private theorem tendsto_slab_right {n : ℕ} {Ω : Set (Space n)} (hΩ : MeasurableSet Ω)
    {f : TimeSpace n → ℝ} {τ : ℝ} (hτ : 0 < τ) (hf : IntegrableOn f (Ioo 0 τ ×ˢ Ω)) :
    Tendsto (fun k : ℕ => ∫ p in Ioo (τ - τ / (k + 2)) τ ×ˢ Ω, f p) atTop (𝓝 0) := by
  have hI : ⋂ k : ℕ, Ioo (τ - τ / (k + 2)) τ ×ˢ Ω = ∅ := by
    ext ⟨t, x⟩
    simp only [mem_iInter, mem_prod, mem_Ioo, mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨k, hk⟩ := exists_lt_sub_div (h 0).1.2
    linarith [(h k).1.1]
  have hanti : Antitone fun k : ℕ => Ioo (τ - τ / (k + 2)) τ ×ˢ Ω := fun k l hkl =>
    Set.prod_mono (Ioo_subset_Ioo (sub_div_mono hτ.le hkl) le_rfl) Subset.rfl
  have h := tendsto_setIntegral_of_antitone (μ := volume) (f := f)
    (fun k => measurableSet_Ioo.prod hΩ) hanti ⟨0, hf.mono_set (Set.prod_mono
      (Ioo_subset_Ioo (by norm_num [div_le_self hτ.le]) le_rfl) Subset.rfl)⟩
  rwa [hI, setIntegral_empty] at h

private theorem hom_unique {n : ℕ} {M : Model n} (hM : M.Hypotheses) (u : Supply M.T)
    {w : EnergyL2 M.Ω M.T} (hw : w ∈ energySpace hM.isOpen_Ω M.T)
    (h0 : ∀ φ : Test (terminalDomain hM.isOpen_Ω M.T), ⟪w, weakTest hM u φ⟫_ℝ = 0) :
    w.fst = 0 := by
  have hΩm := hM.isOpen_Ω.measurableSet
  have hT := hM.T_pos
  obtain ⟨V, hV, hlim⟩ := mem_closure_iff_seq_limit.mp hw
  choose v hv using hV
  have hlim' : Tendsto (fun m => testEnergy M.Ω M.T _ (v m)) atTop (𝓝 w) := by
    simpa only [hv] using hlim
  obtain ⟨B, hB0, hB'⟩ := growth_uniform_bound hM (norm_nonneg u)
  have hB : ∀ t ∈ Icc 0 M.T, |M.d (drugConcentration M.M₀ u t)| ≤ B :=
    fun t ht => hB' u le_rfl t ht
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_smoothTransition
  obtain ⟨k₀, k₁, hk₀, hk⟩ := hM.k_bounds
  have hk' : ∀ x ∈ M.Ω, |M.k x| ≤ k₁ := fun x hx =>
    abs_le.2 ⟨by linarith [(hk x hx).1, (hk x hx).2], (hk x hx).2⟩
  let F : ℝ → ℝ → ℝ := fun a b => ∫ p in Ioo a b ×ˢ M.Ω, w.fst p ^ 2
  have hyi : IntegrableOn (fun p => w.fst p ^ 2) (cylinder M.Ω M.T) :=
    (Lp.memLp w.fst).integrable_sq
  have hFi (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ M.T) :
      IntegrableOn (fun p => w.fst p ^ 2) (Ioo a b ×ˢ M.Ω) :=
    hyi.mono_set (Set.prod_mono (Ioo_subset_Ioo ha hb) Subset.rfl)
  have hF0 (a b : ℝ) : 0 ≤ F a b := integral_nonneg fun p => sq_nonneg _
  have hineq : ∀ τ₀ τ ε, 0 ≤ τ₀ → τ₀ ≤ τ → τ < M.T → 0 < ε → ε ≤ τ →
      F 0 (τ - ε) ≤ C * F (τ - ε) τ + B * (2 * τ₀ * F 0 τ₀ + 2 * (τ - τ₀) * F τ₀ τ) := by
    intro τ₀ τ ε hτ₀ hτ₀τ hτ hε hετ
    let Kc := 2 + 2 * (C / ε + B) ^ 2 * M.T ^ 2 + k₁ ^ 2 * M.T ^ 2
    have hKc : 0 ≤ Kc := by positivity
    have he : Tendsto (fun m => ‖testEnergy M.Ω M.T _ (v m) - w‖ *
        (√Kc * ‖testEnergy M.Ω M.T _ (v m)‖)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m => ‖testEnergy M.Ω M.T _ (v m) - w‖) atTop (𝓝 0) := by
        simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.1 hlim'
      simpa using h1.mul ((hlim'.norm).const_mul √Kc)
    have hle (m : ℕ) : ∫ p in Ioo 0 (τ - ε) ×ˢ M.Ω, v m p ^ 2 ≤
        ‖testEnergy M.Ω M.T _ (v m) - w‖ * (√Kc * ‖testEnergy M.Ω M.T _ (v m)‖) +
          C * (∫ p in Ioo (τ - ε) τ ×ˢ M.Ω, v m p ^ 2) +
          B * (2 * τ₀ * (∫ p in Ioo 0 τ₀ ×ˢ M.Ω, v m p ^ 2) +
            2 * (τ - τ₀) * ∫ p in Ioo τ₀ τ ×ˢ M.Ω, v m p ^ 2) := by
      have hmain := main_ineq hM u hB0 hB hC0 hC hτ₀ hτ₀τ hτ hε hετ (v m)
      have hnorm := norm_weakTest_primTest_le hM u hB0 hB hC0 hC hk' (by linarith) hτ hε (v m)
      have hip : ⟪testEnergy M.Ω M.T _ (v m),
          weakTest hM u (primTest hM.isOpen_Ω hε hτ (v m))⟫_ℝ ≤
          ‖testEnergy M.Ω M.T _ (v m) - w‖ * (√Kc * ‖testEnergy M.Ω M.T _ (v m)‖) := by
        rw [show ⟪testEnergy M.Ω M.T _ (v m), weakTest hM u (primTest hM.isOpen_Ω hε hτ (v m))⟫_ℝ =
          ⟪testEnergy M.Ω M.T _ (v m) - w, weakTest hM u (primTest hM.isOpen_Ω hε hτ (v m))⟫_ℝ by
          rw [inner_sub_left, h0, sub_zero]]
        refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        calc ‖weakTest hM u (primTest hM.isOpen_Ω hε hτ (v m))‖
            = √(‖weakTest hM u (primTest hM.isOpen_Ω hε hτ (v m))‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ √(Kc * ‖testEnergy M.Ω M.T _ (v m)‖ ^ 2) := Real.sqrt_le_sqrt hnorm
          _ = √Kc * ‖testEnergy M.Ω M.T _ (v m)‖ := by
              rw [Real.sqrt_mul hKc, Real.sqrt_sq (norm_nonneg _)]
      linarith
    have hR := ((he.add ((slab_tendsto hlim' (a := τ - ε) (b := τ) (by linarith)
      hτ.le).const_mul C)).add ((((slab_tendsto hlim' (a := 0) (b := τ₀) le_rfl
      (by linarith)).const_mul (2 * τ₀)).add ((slab_tendsto hlim' (a := τ₀) (b := τ) hτ₀
      hτ.le).const_mul (2 * (τ - τ₀)))).const_mul B))
    rw [zero_add] at hR
    exact le_of_tendsto_of_tendsto' (slab_tendsto hlim' le_rfl (by linarith)) hR hle
  have hstep : ∀ τ₀ τ, 0 ≤ τ₀ → τ₀ ≤ τ → τ < M.T → 0 < τ → F 0 τ₀ = 0 →
      4 * B * (τ - τ₀) ≤ 1 → F 0 τ = 0 := by
    intro τ₀ τ hτ₀ hτ₀τ hτ hτ0 hF hδ
    have hεpos (k : ℕ) : 0 < τ / (k + 2) := by positivity
    have hεle (k : ℕ) : τ / (k + 2) ≤ τ := div_le_self hτ0.le (by linarith [k.cast_nonneg (α := ℝ)])
    have hL := tendsto_slab_left hΩm hτ0 (hFi 0 τ le_rfl hτ.le)
    have hR := tendsto_slab_right hΩm hτ0 (hFi 0 τ le_rfl hτ.le)
    have hlim2 : F 0 τ ≤ C * 0 + B * (2 * τ₀ * F 0 τ₀ + 2 * (τ - τ₀) * F τ₀ τ) :=
      le_of_tendsto_of_tendsto' hL ((hR.const_mul C).add tendsto_const_nhds)
        fun k => hineq τ₀ τ (τ / (k + 2)) hτ₀ hτ₀τ hτ (hεpos k) (hεle k)
    rw [hF] at hlim2
    have h1 : F τ₀ τ ≤ F 0 τ := setIntegral_mono_set (hFi 0 τ le_rfl hτ.le)
      (Eventually.of_forall fun p => sq_nonneg _)
      (Eventually.of_forall fun _ hx => Set.prod_mono (Ioo_subset_Ioo_left hτ₀) Subset.rfl hx)
    have h2 := hF0 0 τ
    have h3 := hF0 τ₀ τ
    have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hB0 (sub_nonneg.2 hτ₀τ))
    have h5 := mul_le_mul_of_nonneg_right hδ h2
    exact le_antisymm (by nlinarith) h2
  let δ := 1 / (4 * B + 4)
  have hδ : 0 < δ := by positivity
  have hδB : 4 * B * δ ≤ 1 := by
    simp only [δ]
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have hind : ∀ j : ℕ, ∀ τ, 0 ≤ τ → τ < M.T → τ ≤ j * δ → F 0 τ = 0 := by
    intro j
    induction j with
    | zero =>
      intro τ hτ0 _ hτj
      have : τ = 0 := le_antisymm (by simpa using hτj) hτ0
      simp [F, this]
    | succ j ih =>
      intro τ hτ0 hτT hτj
      by_cases h : τ ≤ j * δ
      · exact ih τ hτ0 hτT h
      · have h' := not_le.1 h
        have hj0 : 0 ≤ (j : ℝ) * δ := by positivity
        refine hstep (j * δ) τ hj0 h'.le hτT (by linarith) (ih _ hj0 (by linarith) le_rfl) ?_
        have : τ - j * δ ≤ δ := by
          push_cast at hτj
          linarith
        nlinarith
  obtain ⟨J, hJ⟩ := exists_nat_ge (M.T / δ)
  have hTJ : M.T ≤ J * δ := (div_le_iff₀ hδ).1 hJ
  have hL := tendsto_slab_left hΩm hT (hFi 0 M.T le_rfl le_rfl)
  have hzero (k : ℕ) : F 0 (M.T - M.T / (k + 2)) = 0 := by
    have hk : 0 < M.T / (k + 2) := by positivity
    have hk' : M.T / (k + 2) ≤ M.T := div_le_self hT.le (by linarith [k.cast_nonneg (α := ℝ)])
    exact hind J _ (by linarith) (by linarith) (by linarith)
  have hz : (fun k : ℕ => ∫ p in Ioo 0 (M.T - M.T / (k + 2)) ×ˢ M.Ω, w.fst p ^ 2) =
      fun _ => 0 := funext hzero
  rw [hz] at hL
  have hFT : F 0 M.T = 0 := tendsto_nhds_unique hL tendsto_const_nhds
  have hn : ‖w.fst‖ ^ 2 = 0 := (integral_sq_eq_norm_sq w.fst).symm.trans hFT
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hn)

private theorem feasible_nonempty {n : ℕ} {P : Problem n} (hP : P.Hypotheses)
    (h6 : P.WindowCompatible) : ∃ w, feasible P w := by
  obtain ⟨u, hu, hwin⟩ := exists_loadingSupply hP h6
  let v := hu.toLp u
  obtain ⟨_, hCst⟩ := exists_stateL2 hP.toHypotheses (norm_nonneg v)
  obtain ⟨z, hz, -, hstate⟩ := hCst v le_rfl
  have he (t : ℝ) (ht : t ∈ Icc 0 P.T) :
      drugConcentration P.M₀ v t = drugConcentration P.M₀ u t := by
    have hv := concentrationEval_eq hP.M₀_pos.le ht (Lp.memLp v)
    rw [Lp.toLp_coeFn] at hv
    exact hv.symm.trans (concentrationEval_eq hP.M₀_pos.le ht hu)
  refine ⟨WithLp.toLp 2 (z, v), (feasible_iff hP _).2 ⟨hz, hstate, ?_, ?_⟩⟩
  · intro t ht
    change drugConcentration P.M₀ v t ≤ P.sPlus
    rw [he t (Ioo_subset_Icc_self ht)]
    exact hwin.1 t ht
  · intro t ht
    change P.sMinus ≤ drugConcentration P.M₀ v t
    rw [he t ⟨hP.t₀_pos.le.trans ht.1.le, ht.2.le⟩]
    exact hwin.2 t ht

private theorem state_fst_unique {n : ℕ} {M : Model n} (hM : M.Hypotheses) (u : Supply M.T)
    {z z' : EnergyL2 M.Ω M.T} (hz : z ∈ energySpace hM.isOpen_Ω M.T)
    (hz' : z' ∈ energySpace hM.isOpen_Ω M.T)
    (h : ∀ φ : Test (terminalDomain hM.isOpen_Ω M.T),
      ⟪z, weakTest hM u φ⟫_ℝ = ⟪z', weakTest hM u φ⟫_ℝ) :
    z.fst = z'.fst := by
  have h0 := hom_unique hM u (sub_mem hz hz') fun φ => by rw [inner_sub_left, h φ, sub_self]
  rw [WithLp.sub_fst] at h0
  exact sub_eq_zero.1 h0

private theorem bounded_replacement {n : ℕ} {P : Problem n} (hP : P.Hypotheses) (C : ℝ) :
    ∃ R : ℝ, ∀ w : TripleL2 P, feasible P w → costL2 P w ≤ C →
      ∃ w', feasible P w' ∧ costL2 P w' = costL2 P w ∧ ‖w'‖ ≤ R := by
  let C' := max 0 C
  have hC' : 0 ≤ C' := le_max_left _ _
  let U := √(2 * C' / P.controlCost)
  have hU : 0 ≤ U := sqrt_nonneg _
  have hU_sq : U ^ 2 = 2 * C' / P.controlCost := sq_sqrt (by positivity [hP.controlCost_pos])
  obtain ⟨Cst, hCst⟩ := exists_stateL2 hP.toHypotheses hU
  refine ⟨√(Cst ^ 2 + U ^ 2), fun w hw hcost => ?_⟩
  have hc : (1 / 2) * ‖w.fst.fst‖ ^ 2 + (P.controlCost / 2) * ‖w.snd‖ ^ 2 ≤ C' :=
    (costL2_eq w) ▸ hcost.trans (le_max_right _ _)
  have hu : ‖w.snd‖ ^ 2 ≤ U ^ 2 := by
    rw [hU_sq, le_div_iff₀ hP.controlCost_pos]
    linarith [sq_nonneg ‖w.fst.fst‖]
  obtain ⟨z, hzK, hzn, hzs⟩ := hCst w.snd (le_of_sq_le_sq hu hU)
  obtain ⟨hwK, hws, hwin⟩ := (feasible_iff hP w).1 hw
  have huniq : z.fst = w.fst.fst :=
    state_fst_unique hP.toHypotheses w.snd hzK hwK fun φ => (hzs φ).trans (hws φ).symm
  let w' : TripleL2 P := WithLp.toLp 2 (z, w.snd)
  refine ⟨w', (feasible_iff hP w').2 ⟨hzK, hzs, hwin⟩, ?_, ?_⟩
  · rw [costL2_eq, costL2_eq]
    change (1 / 2) * ‖z.fst‖ ^ 2 + (P.controlCost / 2) * ‖w.snd‖ ^ 2 = _
    rw [huniq]
  · have hz2 : ‖z‖ ^ 2 ≤ Cst ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzn 2
    calc ‖w'‖ = √(‖w'‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(Cst ^ 2 + U ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [WithLp.prod_norm_sq_eq_of_L2]
        exact add_le_add hz2 hu

end Helpers

/-- **Existence of a drug-window-constrained optimal control.** Let the problem `P` satisfy
(i)–(ii) with `λ > 0`, `s₋ > 0` and `t₀ > 0` (`Problem.Hypotheses`), and the window compatibility
condition (6), `(1 - e^{-M₀ T}) / (1 - e^{-M₀ t₀}) · s₋ ≤ s₊` (`Problem.WindowCompatible`). Then
Problem (P) has a solution: a supply `u ∈ L²(0, T)` with state `(y, g)` whose concentration
satisfies `s ≤ s₊` on `(0, T)` and `s ≥ s₋` on `(t₀, T)`, minimizing
`J(y, u) = ½ ∫_Q y² + (λ / 2) ∫_{(0, T)} u²` among all such triples (`Problem.IsOptimal`).

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 1,
https://doi.org/10.48550/arXiv.2407.08345. -/
public theorem exists_isOptimal {n : ℕ} (P : Problem n) (hP : P.Hypotheses)
    (h6 : P.WindowCompatible) :
    ∃ y g u, P.IsOptimal y g u :=
  exists_isOptimal_of_bounded_sublevels hP (feasible_nonempty hP h6) (bounded_replacement hP)

end WantedExt.Biology.CancerGenomics.DrugWindowTumorControlWanted

end

open Real Set Filter Topology MeasureTheory
open scoped ContDiff Distributions InnerProductSpace ENNReal
open Domains.Biology.CancerGenomics.DrugWindowConcentration
  Domains.Biology.CancerGenomics.DrugWindowTumorControl

namespace WantedExt.Biology.CancerGenomics.DrugWindowTumorControlWanted

-- Forced forward problems and the weak backward equation.

private def Forced {n : ℕ} {M : Model n} (hM : M.Hypotheses) (u : Supply M.T)
    (f z : EnergyL2 M.Ω M.T) : Prop :=
  z ∈ energySpace hM.isOpen_Ω M.T ∧ ∀ φ : Test (terminalDomain hM.isOpen_Ω M.T),
    ⟪z, weakTest hM u φ⟫_ℝ = ⟪f, testEnergy M.Ω M.T _ φ⟫_ℝ

-- Coercivity controls a zero-initial-data solution by its distributed load.
private theorem forced_solve {n : ℕ} {M : Model n} (hM : M.Hypotheses) (u : Supply M.T) :
    ∃ C ≥ 0, ∀ f : EnergyL2 M.Ω M.T, ∃ z, Forced hM u f z ∧ ‖z‖ ≤ C * ‖f‖ := by
  let K := energySpace hM.isOpen_Ω M.T
  have : CompleteSpace K := (energySpace_closed hM.isOpen_Ω M.T).completeSpace_coe
  let S := terminalDomain hM.isOpen_Ω M.T
  let A : Test S →ₗ[ℝ] K := K.orthogonalProjectionOnto.toLinearMap.comp (weakTestMap hM u S)
  obtain ⟨b, hb, hbu⟩ := growth_uniform_bound hM (norm_nonneg u)
  obtain ⟨k, _, hk, hk'⟩ := hM.k_bounds
  let B := b + 1
  let W := exp (2 * B * M.T)
  let β := min 1 k
  have hβ : 0 < β := lt_min zero_lt_one hk
  have hB : 0 ≤ B := by
    dsimp [B]
    linarith
  have hW : 0 < W := exp_pos _
  have hA (φ : Test S) : A φ = K.orthogonalProjectionOnto (weakTest hM u φ) :=
    congrArg K.orthogonalProjectionOnto (weakTestMap_apply hM u φ)
  have ha (φ : Test S) : ‖testEnergy M.Ω M.T S φ‖ ≤ (W / β) * ‖A φ‖ := by
    let v : K := ⟨_, testEnergy_mem_energySpace hM.isOpen_Ω M.T (weightedTest B φ)⟩
    have he : ⟪v, A φ⟫_ℝ = ⟪(v : EnergyL2 M.Ω M.T), weakTest hM u φ⟫_ℝ := by
      rw [hA, inner_projection_eq]
    have hco := weightedTest_coercive hM u hB (fun t ht => add_le_add
      ((le_abs_self _).trans (hbu u le_rfl t ht)) (le_refl 1)) hk.le (fun x hx => (hk' x hx).1) φ
    rw [← he] at hco
    have hnn := hco.trans ((real_inner_le_norm v (A φ)).trans
      (mul_le_mul_of_nonneg_right (weightedTest_norm_le hM.isOpen_Ω hB φ) (norm_nonneg _)))
    by_cases hz : ‖testEnergy M.Ω M.T S φ‖ = 0
    · rw [hz]
      positivity
    · have hz' := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
      apply le_of_mul_le_mul_right _ hz'
      change β * _ ^ 2 + (1 / 2) * _ ^ 2 ≤ W * _ * _ at hnn
      nlinarith only [hnn, sq_nonneg ‖traceL2 hM S φ‖]
  refine ⟨W / β, div_nonneg hW.le hβ.le, fun f => ?_⟩
  let L := (InnerProductSpace.toDual ℝ _ f).toLinearMap.comp (testEnergy M.Ω M.T S)
  obtain ⟨z, hz, he⟩ := exists_inner_eq_of_bound A L (mul_nonneg (div_nonneg hW.le hβ.le)
    (norm_nonneg f)) (fun φ => by
      change |⟪f, testEnergy M.Ω M.T _ φ⟫_ℝ| ≤ _
      calc
        _ ≤ ‖f‖ * ‖testEnergy M.Ω M.T S φ‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖f‖ * ((W / β) * ‖A φ‖) := mul_le_mul_of_nonneg_left (ha φ) (norm_nonneg _)
        _ = _ := by ring)
  refine ⟨z, ⟨z.property, fun φ => ?_⟩, hz⟩
  have hL (ψ : Test S) : L ψ = ⟪f, testEnergy M.Ω M.T S ψ⟫_ℝ := by simp [L]
  simpa only [hA, inner_projection_eq, hL] using he φ

-- Riesz represents the density response to distributed loads by an energy-class pair.
private theorem adjoint_moment {n : ℕ} {M : Model n} (hM : M.Hypotheses) (u : Supply M.T)
    (y : ScalarL2 M.Ω M.T) : ∃ p : EnergyL2 M.Ω M.T, p ∈ energySpace hM.isOpen_Ω M.T ∧
      ∀ f z, Forced hM u f z → ⟪p, f⟫_ℝ = -⟪y, z.fst⟫_ℝ := by
  let E := EnergyL2 M.Ω M.T
  let K := energySpace hM.isOpen_Ω M.T
  have : CompleteSpace K := (energySpace_closed hM.isOpen_Ω M.T).completeSpace_coe
  let G : Submodule ℝ (E × E) := {
    carrier := {w | Forced hM u w.1 w.2}
    zero_mem' := ⟨K.zero_mem, fun _ => by simp⟩
    add_mem' := fun {a b} ha hb => ⟨K.add_mem ha.1 hb.1, fun φ => by
      change ⟪a.2 + b.2, _⟫_ℝ = ⟪a.1 + b.1, _⟫_ℝ
      rw [inner_add_left, inner_add_left, ha.2 φ, hb.2 φ]⟩
    smul_mem' := fun r a ha => ⟨K.smul_mem r ha.1, fun φ => by
      change ⟪r • a.2, _⟫_ℝ = ⟪r • a.1, _⟫_ℝ
      rw [real_inner_smul_left, real_inner_smul_left, ha.2 φ]⟩ }
  let A : G →ₗ[ℝ] K := K.orthogonalProjectionOnto.toLinearMap.comp
      ((LinearMap.fst ℝ E E).comp G.subtype)
  let L : G →ₗ[ℝ] ℝ := -((InnerProductSpace.toDual ℝ _ y).toLinearMap.comp
    ((WithLp.fstL 2 ℝ _ _).toLinearMap.comp ((LinearMap.snd ℝ E E).comp G.subtype)))
  have hL (w : G) : L w = -⟪y, w.val.2.fst⟫_ℝ := by simp [L]
  obtain ⟨C, hC, hsolve⟩ := forced_solve hM u
  have hb (w : G) : ‖L w‖ ≤ (‖y‖ * C) * ‖A w‖ := by
    obtain ⟨z, hz, hc⟩ := hsolve (A w : E)
    have hw := w.property
    change Forced hM u w.val.1 w.val.2 at hw
    have he : w.val.2.fst = z.fst := by
      apply sub_eq_zero.mp
      apply hom_unique hM u (w := w.val.2 - z) (K.sub_mem hw.1 hz.1)
      intro φ
      rw [inner_sub_left, hw.2, hz.2, sub_eq_zero]
      let v : K := ⟨_, testEnergy_mem_energySpace hM.isOpen_Ω M.T φ⟩
      have hip := inner_projection_eq K v w.val.1
      exact (real_inner_comm ..).trans (hip.symm.trans (real_inner_comm ..))
    rw [hL, norm_neg, Real.norm_eq_abs, he, mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((WithLp.norm_fst_le _ z).trans hc) (norm_nonneg _))
  obtain ⟨p, _, hp⟩ := exists_inner_eq_of_bound A L (mul_nonneg (norm_nonneg _) hC) hb
  refine ⟨p, p.property, fun f z hz => ?_⟩
  let w : G := ⟨(f, z), hz⟩
  have he := hp w
  rw [hL, show A w = K.orthogonalProjectionOnto f from rfl, inner_projection_eq] at he
  exact he

private noncomputable def initialDomain {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω) :
    TopologicalSpace.Opens (TimeSpace n) := ⟨Ioi 0 ×ˢ Ω, isOpen_Ioi.prod hΩ⟩

-- Vanishing at opposite endpoints eliminates both traces in time integration by parts.
private theorem cross_time_integral {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    (ψ : Test (initialDomain hM.isOpen_Ω)) (φ : Test (terminalDomain hM.isOpen_Ω M.T)) :
    ∫ q in cylinder M.Ω M.T, ψ q * timeDerivative φ q + φ q * timeDerivative ψ q = 0 := by
  let F := fun q => ψ q * timeDerivative φ q + φ q * timeDerivative ψ q
  have hi : IntegrableOn F (cylinder M.Ω M.T) :=
    ((test_memLp ψ).integrable_mul (test_memLp (timeDerivative φ))).add
      ((test_memLp φ).integrable_mul (test_memLp (timeDerivative ψ)))
  have hμ : volume.restrict (cylinder M.Ω M.T) =
      (volume.restrict (Ioo 0 M.T)).prod (volume.restrict M.Ω) := by
        rw [Measure.prod_restrict]
        rfl
  change (∫ q, F q ∂volume.restrict (cylinder M.Ω M.T)) = 0
  rw [hμ, integral_prod_symm _ (hμ ▸ hi : Integrable F _)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x _
  have hψ : ψ (0, x) = 0 := image_eq_zero_of_notMem_tsupport fun hs =>
      (lt_irrefl 0) (ψ.tsupport_subset hs).1
  have hφ : φ (M.T, x) = 0 := image_eq_zero_of_notMem_tsupport fun hs =>
      (lt_irrefl M.T) (φ.tsupport_subset hs).1
  have hd (t : ℝ) : HasDerivAt (fun s => ψ (s, x) * φ (s, x)) (F (t, x)) t := by
    have dψ := (ψ.contDiff.differentiable (by simp)).comp (differentiable_id.prodMk
        (differentiable_const x))
    have dφ := (φ.contDiff.differentiable (by simp)).comp (differentiable_id.prodMk
        (differentiable_const x))
    change Differentiable ℝ (fun s => ψ (s, x)) at dψ
    change Differentiable ℝ (fun s => φ (s, x)) at dφ
    apply ((dψ t).hasDerivAt.mul (dφ t).hasDerivAt).congr_deriv
    simp only [F, timeDerivative_apply]
    ring
  have hc : Continuous fun t => F (t, x) := by
    unfold F
    fun_prop
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hM.T_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _),
      hψ, hφ]
  ring

private noncomputable def backwardTest {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    (u : Supply M.T) {S : TopologicalSpace.Opens (TimeSpace n)} (φ : Test S) : EnergyL2 M.Ω M.T :=
  WithLp.toLp 2 (((test_memLp (timeDerivative φ)).sub (memLp_reaction hM u φ)).toLp _,
    (memLp_weightedGradient hM φ).toLp _)

private theorem backward_pairing {n : ℕ} {M : Model n} (hM : M.Hypotheses) (u : Supply M.T)
    {S : TopologicalSpace.Opens (TimeSpace n)} (φ : Test S) (w : EnergyL2 M.Ω M.T) :
    let F := fun q : TimeSpace n => w.fst q * timeDerivative φ q +
      M.k q.2 * inner ℝ (w.snd q) (spatialGradient φ q) -
      M.d (drugConcentration M.M₀ u q.1) * w.fst q * φ q
    IntegrableOn F (cylinder M.Ω M.T) ∧ ⟪w, backwardTest hM u φ⟫_ℝ = ∫ q in cylinder M.Ω M.T,
      F q := by
  let a := backwardTest hM u φ
  let v := fun q => ⟪w.fst q, a.fst q⟫_ℝ + ⟪w.snd q, a.snd q⟫_ℝ
  have h₁ := L2.integrable_inner (𝕜 := ℝ) w.fst a.fst
  have h₂ := L2.integrable_inner (𝕜 := ℝ) w.snd a.snd
  have hf : ⇑a.fst =ᵐ[volume.restrict (cylinder M.Ω M.T)] fun q => timeDerivative φ q -
      M.d (drugConcentration M.M₀ u q.1) * φ q :=
    ((test_memLp (timeDerivative φ)).sub (memLp_reaction hM u φ)).coeFn_toLp
  have hg : ⇑a.snd =ᵐ[volume.restrict (cylinder M.Ω M.T)] fun q => M.k q.2 • spatialGradient φ q :=
    (memLp_weightedGradient hM φ).coeFn_toLp
  intro F
  have hcon : v =ᵐ[volume.restrict (cylinder M.Ω M.T)] F := by
    filter_upwards [hf, hg] with q hq hq'
    dsimp only [v]
    rw [hq, hq', real_inner_smul_right, Real.inner_apply]
    dsimp only [F]
    ring
  refine ⟨(h₁.add h₂).congr hcon, ?_⟩
  rw [← integral_congr_ae hcon, WithLp.prod_inner_apply]
  exact (integral_add h₁ h₂).symm

private theorem forced_test {n : ℕ} {M : Model n} (hM : M.Hypotheses) (u : Supply M.T)
    (ψ : Test (initialDomain hM.isOpen_Ω)) :
    Forced hM u (backwardTest hM u ψ) (testEnergy M.Ω M.T _ ψ) := by
  let z := testEnergy M.Ω M.T _ ψ
  refine ⟨(energySpace_iff hM.isOpen_Ω z).mpr ?_, fun φ => ?_⟩
  · refine ⟨Lp.memLp _, Lp.memLp _, fun _ t x => ψ (t, x), fun _ =>
        ⟨ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans (Set.prod_mono
          (subset_univ _) Subset.rfl)⟩, ?_⟩
    have h0 : (∫ p in cylinder M.Ω M.T, (ψ (p.1, p.2) - z.fst (p.1, p.2)) ^ 2 +
        ‖gradient (fun x => ψ (p.1, x)) p.2 - z.snd (p.1, p.2)‖ ^ 2) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [testEnergy_fst_ae ψ, testEnergy_snd_ae ψ] with q h₁ h₂
      simp [z, h₁, h₂, spatialGradient_apply]
    simp [h0]
  · let v := testEnergy M.Ω M.T _ φ
    let H (q : TimeSpace n) := v.fst q * timeDerivative ψ q +
      M.k q.2 * ⟪v.snd q, spatialGradient ψ q⟫_ℝ - M.d (drugConcentration M.M₀ u q.1) *
        v.fst q * ψ q
    let F (q : TimeSpace n) := ψ q * timeDerivative φ q + φ q * timeDerivative ψ q
    have hi : IntegrableOn F (cylinder M.Ω M.T) :=
      ((test_memLp ψ).integrable_mul (test_memLp (timeDerivative φ))).add
        ((test_memLp φ).integrable_mul (test_memLp (timeDerivative ψ)))
    have he := backward_pairing hM u ψ v
    rw [← real_inner_comm (backwardTest hM u ψ), he.2, weakTest_eq_integral]
    change _ = ∫ q in cylinder M.Ω M.T, H q
    have hF : (∫ q in cylinder M.Ω M.T, F q) = 0 := cross_time_integral hM ψ φ
    have hsub : (∫ q in cylinder M.Ω M.T, H q - F q) = ∫ q in cylinder M.Ω M.T, H q := by
      rw [integral_sub he.1 hi, hF, sub_zero]
    apply Eq.trans _ hsub
    apply integral_congr_ae
    filter_upwards [testEnergy_fst_ae ψ, testEnergy_snd_ae ψ, testEnergy_fst_ae φ,
      testEnergy_snd_ae φ]
      with q ha hb hc hd
    dsimp only [H, F, v]
    rw [ha, hb, hc, hd, spatialGradient_apply, spatialGradient_apply, timeDerivative_apply,
      timeDerivative_apply, real_inner_comm (gradient (fun x => ψ (q.1, x)) q.2)]
    ring

private theorem exists_backward_moment {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo 0 M.T)))
    {y : ℝ → Space n → ℝ} (hy : MemLp (Function.uncurry y) 2 (volume.restrict (cylinder M.Ω M.T))) :
    ∃ p : EnergyL2 M.Ω M.T,
      IsBackwardWeakSolution M.Ω M.k (fun t => M.d (drugConcentration M.M₀ u t)) (fun t x => -y t x)
        M.T (fun t x => p.fst (t, x)) (fun t x => p.snd (t, x)) ∧
      ∀ f z, Forced hM (hu.toLp u) f z → ⟪p, f⟫_ℝ = -⟪hy.toLp _, z.fst⟫_ℝ := by
  let v := hu.toLp u
  let Y := hy.toLp (Function.uncurry y)
  obtain ⟨p, hp, hm⟩ := adjoint_moment hM v Y
  refine ⟨p, ⟨(energySpace_iff hM.isOpen_Ω p).mp hp, fun φ hφ => ?_⟩, hm⟩
  let ψ : Test (initialDomain hM.isOpen_Ω) := ⟨_, hφ.1, hφ.2.1, hφ.2.2⟩
  have hψ (q : TimeSpace n) : ψ q = φ q.1 q.2 := rfl
  have hpair : ⟪Y, (testEnergy M.Ω M.T _ ψ).fst⟫_ℝ = ∫ q in cylinder M.Ω M.T, y q.1 q.2 * ψ q := by
    rw [pairing_eq_integral hy.coeFn_toLp (testEnergy_fst_ae ψ)]
    apply integral_congr_ae
    exact ae_of_all _ fun q => mul_comm _ _
  have hc (t : ℝ) (ht : t ∈ Icc 0 M.T) : drugConcentration M.M₀ v t =
      drugConcentration M.M₀ u t := by
    have hv := concentrationEval_eq hM.M₀_pos.le ht (Lp.memLp v)
    rw [Lp.toLp_coeFn] at hv
    exact hv.symm.trans (concentrationEval_eq hM.M₀_pos.le ht hu)
  have he := hm _ _ (forced_test hM v ψ)
  have hparts := backward_pairing hM v ψ p
  rw [hparts.2, hpair] at he
  have hi := hy.integrable_mul (test_memLp (μ := volume.restrict (cylinder M.Ω M.T)) ψ)
  have hsum := integral_add hparts.1 hi
  apply Eq.trans (integral_congr_ae ?_) (hsum.trans (eq_neg_iff_add_eq_zero.mp he))
  filter_upwards [ae_cylinder hM.isOpen_Ω M.T] with q hq
  simp only [timeDerivative_apply, spatialGradient_apply, hψ, hc _ (Ioo_subset_Icc_self hq.1),
    Pi.mul_apply, neg_mul, sub_neg_eq_add]
  rfl

open MathlibExt.Analysis.ODE.Caratheodory

private def TerminalEq (M T : ℝ) (f z : ℝ → ℝ) : Prop :=
  IntervalIntegrable (fun r => f r - M * z r) volume 0 T ∧
    ∀ t ∈ Icc 0 T, z t = ∫ r in t..T, f r - M * z r

-- Reversing time converts the terminal integral into an initial-value equation.
private theorem terminalEq_iff {M T : ℝ} (hT : 0 ≤ T) {f z : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) :
    TerminalEq M T f z ↔ EqOn z (fun t => drugConcentration M (fun r => f (T - r)) (T - t))
      (Icc 0 T) := by
  let v := fun r => f (T - r)
  let w := fun r => z (T - r)
  have hv : IntegrableOn v (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp (by simpa [v] using
      (hf.comp_sub_left T).symm)
  have href (r : ℝ) (hr : r ∈ Icc 0 T) : T - r ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩
  let A := (-M) • ContinuousLinearMap.id ℝ ℝ
  let B := ContinuousLinearMap.id ℝ ℝ
  have hF (r : ℝ) : A (w r) + B (v r) = (fun s => f s - M * z s) (T - r) := by
    simp only [A, B, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, w, v, neg_mul]
    ring
  constructor
  · rintro ⟨hi, he⟩
    have hw : IsSolution A B 0 T v 0 w := by
      apply (isSolution_iff_integral hT hv).mpr
      simp only [hF, zero_add]
      refine ⟨by simpa using (hi.comp_sub_left T).symm, fun t ht => ?_⟩
      rw [intervalIntegral.integral_comp_sub_left (fun r => f r - M * z r), sub_zero]
      exact he _ (href t ht)
    intro t ht
    simpa [w] using eqOn_drugConcentration hT hv hw (href t ht)
  · intro hz
    have he : EqOn w (drugConcentration M v) (Icc 0 T) := by
      intro t ht
      simpa [w, v] using hz (href t ht)
    obtain ⟨hi, heq⟩ := (isSolution_iff_integral hT hv).mp (isSolution_drugConcentration
      (M₀ := M) hT hv)
    have hc (r : ℝ) (hr : r ∈ uIcc 0 T) :
        (-M • ContinuousLinearMap.id ℝ ℝ) (drugConcentration M v r) + B (v r) =
          (fun s => f s - M * z s) (T - r) := by
      rw [← he (by rwa [uIcc_of_le hT] at hr)]
      exact hF r
    have hi' := hi.congr_uIoo (fun r hr => hc r (Ioo_subset_Icc_self hr))
    constructor
    · simpa using (hi'.comp_sub_left T).symm
    · intro t ht
      let r := T - t
      have hr := href t ht
      have hsub : uIcc 0 r ⊆ uIcc 0 T := uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT])
      have H := intervalIntegral.integral_congr (μ := volume) (fun s hs => hc s (hsub hs))
      have e := (he hr).trans (heq r hr)
      rw [H, intervalIntegral.integral_comp_sub_left (fun s => f s - M * z s)] at e
      simpa [w, r] using e

private noncomputable def sourceTerm {n : ℕ} (P : Problem n) (ε : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (u : ℝ → ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  deriv P.d (drugConcentration P.M₀ u t) * (∫ x in P.Ω, y t x * p t x) -
    ε⁻¹ * penaltyGradient P.sPlus P.sMinus P.t₀ (drugConcentration P.M₀ u t) t

-- The product of two space-time L² fields has an L¹ spatial integral in time.
private theorem intervalIntegrable_pairing {n : ℕ} {P : Problem n} (hT : 0 ≤ P.T)
    {y p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : MemLp (Function.uncurry y) 2 (volume.restrict (cylinder P.Ω P.T)))
    (hp : MemLp (Function.uncurry p) 2 (volume.restrict (cylinder P.Ω P.T))) :
    IntervalIntegrable (fun t => ∫ x in P.Ω, y t x * p t x) volume 0 P.T := by
  have hμ : volume.restrict (cylinder P.Ω P.T) =
      (volume.restrict (Ioo 0 P.T)).prod (volume.restrict P.Ω) := by
    rw [Measure.prod_restrict]
    rfl
  have hi := hy.integrable_mul hp
  rw [hμ] at hi
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT, IntegrableOn,
    ← restrict_Ioo_eq_restrict_Icc]
  exact hi.integral_prod_left

-- The active lower penalty switches at the loading time; no continuity at that time is needed.
private theorem intervalIntegrable_sourceTerm {n : ℕ} {P : Problem n} (hT : 0 ≤ P.T)
    (hd : ContDiff ℝ 1 P.d) {ε : ℝ} {y p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 P.T)))
    (hy : MemLp (Function.uncurry y) 2 (volume.restrict (cylinder P.Ω P.T)))
    (hp : MemLp (Function.uncurry p) 2 (volume.restrict (cylinder P.Ω P.T))) :
    IntervalIntegrable (sourceTerm P ε y u p) volume 0 P.T := by
  let s := drugConcentration P.M₀ u
  have : IsFiniteMeasure (volume.restrict (Ioo 0 P.T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hs : ContinuousOn s (uIcc 0 P.T) := by
    rw [uIcc_of_le hT]
    apply continuousOn_drugConcentration hT
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    exact hu.integrable (by norm_num)
  have hc : ContinuousOn (fun t => 2 * max (s t - P.sPlus) 0) (uIcc 0 P.T) := by fun_prop
  have hf : ContinuousOn (fun t => -(2 * max (P.sMinus - s t) 0)) (uIcc 0 P.T) := by fun_prop
  have hfi := hf.intervalIntegrable (μ := volume)
  rw [intervalIntegrable_iff] at hfi
  have hcut := Integrable.indicator hfi (measurableSet_Ici (a := P.t₀))
  have hw : IntervalIntegrable (fun t => penaltyGradient P.sPlus P.sMinus P.t₀ (s t) t)
      volume 0 P.T := by
    apply hc.intervalIntegrable.add
    rw [intervalIntegrable_iff]
    apply hcut.congr
    exact ae_of_all _ fun t => by by_cases ht : P.t₀ ≤ t <;> simp [ht]
  exact ((intervalIntegrable_pairing hT hy hp).continuousOn_mul
    (hd.continuous_deriv_one.comp_continuousOn hs)).sub (hw.const_mul _)

private theorem adjoint_iff_terminalEq {n : ℕ} (P : Problem n) (ε : ℝ)
    (y p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (u : ℝ → ℝ)
    (k : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (z : ℝ → ℝ) :
    P.IsAdjointState ε y u p k z ↔
      IsBackwardWeakSolution P.Ω P.k (fun t => P.d (drugConcentration P.M₀ u t))
          (fun t x => -y t x) P.T p k ∧ TerminalEq P.M₀ P.T (sourceTerm P ε y u p) z := by
  have he : P.adjointRhs ε y u p z = fun t => sourceTerm P ε y u p t - P.M₀ * z t := by
    funext t
    unfold Problem.adjointRhs sourceTerm
    ring
  simp only [Problem.IsAdjointState, TerminalEq, he]

-- Once the parabolic component is known, the scalar adjoint exists and is unique on [0, T].
private theorem extend_backward {n : ℕ} {P : Problem n} (hT : 0 ≤ P.T) (hd : ContDiff ℝ 1 P.d)
    {ε : ℝ} {y p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ → ℝ}
    {k : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 P.T)))
    (hy : MemLp (Function.uncurry y) 2 (volume.restrict (cylinder P.Ω P.T)))
    (hb : IsBackwardWeakSolution P.Ω P.k (fun t => P.d (drugConcentration P.M₀ u t))
      (fun t x => -y t x) P.T p k) :
    ∃ z, P.IsAdjointState ε y u p k z ∧
      ∀ z', P.IsAdjointState ε y u p k z' → EqOn z' z (Icc 0 P.T) := by
  have hf := intervalIntegrable_sourceTerm (ε := ε) hT hd hu hy hb.1.1
  exact ⟨_, (adjoint_iff_terminalEq ..).2 ⟨hb, (terminalEq_iff hT hf).2 (fun _ _ => rfl)⟩,
    fun _ hz => (terminalEq_iff hT hf).1 ((adjoint_iff_terminalEq ..).1 hz).2⟩

-- Integration by parts against a forward concentration turns its variation into a supply variation.
private theorem terminalEq_pair {M T : ℝ} (hT : 0 ≤ T) {f z v : ℝ → ℝ}
    (hv : IntegrableOn v (Icc 0 T)) (hz : TerminalEq M T f z) :
    ∫ t in (0 : ℝ)..T, f t * drugConcentration M v t = ∫ t in (0 : ℝ)..T, z t * v t := by
  let s := drugConcentration M v
  let a := fun t => (-M • ContinuousLinearMap.id ℝ ℝ) (s t) + (ContinuousLinearMap.id ℝ ℝ) (v t)
  let b := fun t => -(f t - M * z t)
  obtain ⟨ha, he⟩ := (isSolution_iff_integral hT hv).mp (isSolution_drugConcentration
    (M₀ := M) hT hv)
  have ha' : IntervalIntegrable a volume 0 T := ha
  have hb : IntervalIntegrable b volume 0 T := hz.1.neg
  have hs (t : ℝ) (ht : t ∈ Icc 0 T) : 0 + (∫ r in 0..t, a r) = s t := (he t ht).symm
  have hzt (t : ℝ) (ht : t ∈ Icc 0 T) : z 0 + (∫ r in 0..t, b r) = z t := by
    have hit := hz.1.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rwa [uIcc_of_le hT] : t ∈ uIcc 0 T))
    rw [hz.2 0 ⟨le_rfl, hT⟩, hz.2 t ht]
    simpa only [b, intervalIntegral.integral_neg, ← sub_eq_add_neg] using
      intervalIntegral.integral_interval_sub_left hz.1 hit
  have hZ : z T = 0 := by simpa using hz.2 T ⟨hT, le_rfl⟩
  have h0 := add_integral_mul_add_integral 0 (z 0) ha' hb
  rw [hs T ⟨hT, le_rfl⟩, hzt T ⟨hT, le_rfl⟩, hZ, mul_zero, zero_mul, zero_add] at h0
  have hc : ContinuousOn z (uIcc 0 T) := by
    exact (continuousOn_const.add
      (hb.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn).congr
      (fun t ht => (hzt t (by rwa [uIcc_of_le hT] at ht)).symm)
  have hi := ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hv).continuousOn_mul hc
  have hsi : ContinuousOn s (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact continuousOn_drugConcentration hT hv
  have hfi : IntervalIntegrable f volume 0 T := by
    apply (hz.1.add (hc.intervalIntegrable.const_mul M)).congr_uIoo
    exact fun _ _ => sub_add_cancel _ _
  have hdiff : (∫ t in (0 : ℝ)..T, z t * v t) - (∫ t in (0 : ℝ)..T, f t * s t) = 0 := by
    rw [← intervalIntegral.integral_sub hi (hfi.mul_continuousOn hsi)]
    apply Eq.trans _ h0.symm
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    dsimp only
    rw [hs t ht, hzt t ht]
    simp only [a, b, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  exact (sub_eq_zero.mp hdiff).symm

-- The weak first variation recovers the pointwise control relation by testing with its residual.
private theorem control_of_firstVariation {M T lam : ℝ} (hT : 0 ≤ T) (hlam : lam ≠ 0)
    {f z u : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 T) (hz : TerminalEq M T f z)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hv : ∀ v : ℝ → ℝ, MemLp v 2 (volume.restrict (Ioo 0 T)) →
      lam * (∫ t in (0 : ℝ)..T, u t * v t) = ∫ t in (0 : ℝ)..T, f t * drugConcentration M v t) :
    u =ᵐ[volume.restrict (Ioo 0 T)] fun t => z t / lam := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hr : IntegrableOn (fun r => f (T - r)) (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp (by simpa using (hf.comp_sub_left T).symm)
  have he := (terminalEq_iff hT hf).mp hz
  have hmap : MapsTo (fun t => T - t) (Icc 0 T) (Icc 0 T) :=
    fun t ht => ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hc : ContinuousOn z (Icc 0 T) := ((continuousOn_drugConcentration (M₀ := M) hT hr).comp
    (continuous_const.sub continuous_id).continuousOn hmap).congr he
  have hz₂ : MemLp z 2 (volume.restrict (Ioo 0 T)) := by
    obtain ⟨B, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    apply MemLp.of_bound (C := B) ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo)
    exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht => hb t (Ioo_subset_Icc_self ht)
  let w := lam • u - z
  have hw : MemLp w 2 (volume.restrict (Ioo 0 T)) := (hu.const_smul _).sub hz₂
  have hwi : IntegrableOn w (Icc 0 T) := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    exact hw.integrable (by norm_num)
  have hi := (hv w hw).trans (terminalEq_pair hT hwi hz)
  simp only [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo] at hi
  have hzero : ∫ t in Ioo 0 T, w t ^ 2 = 0 := by
    have hdiff := sub_eq_zero.mpr hi
    have hui : IntegrableOn (fun t => u t * w t) (Ioo 0 T) := hu.integrable_mul hw
    have hzi : IntegrableOn (fun t => z t * w t) (Ioo 0 T) := hz₂.integrable_mul hw
    rw [← integral_const_mul, ← integral_sub (hui.const_mul lam) hzi] at hdiff
    apply Eq.trans (integral_congr_ae ?_) hdiff
    exact ae_of_all _ fun t => by
      change (lam * u t - z t) ^ 2 = lam * (u t * w t) - z t * w t
      dsimp [w]
      ring
  have hwa := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun t => sq_nonneg
      (w t))) hw.integrable_sq).1 hzero
  filter_upwards [hwa] with t ht
  have ht' : w t = 0 := by simpa using ht
  apply (eq_div_iff hlam).mpr
  change lam * u t - z t = 0 at ht'
  linarith only [ht', mul_comm (u t) lam]

-- Changing the spatial representative on a cylinder-null set does not change the terminal
-- equation.
private theorem adjoint_scalar_eqOn {n : ℕ} {P : Problem n} (hT : 0 ≤ P.T)
    (hd : ContDiff ℝ 1 P.d) {ε : ℝ} {y p q : ℝ → Space n → ℝ} {g k : ℝ → Space n → Space n}
    {u z w : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo 0 P.T)))
    (hy : MemLp (Function.uncurry y) 2 (volume.restrict (cylinder P.Ω P.T)))
    (hp : P.IsAdjointState ε y u p g z) (hq : P.IsAdjointState ε y u q k w)
    (he : Function.uncurry q =ᵐ[volume.restrict (cylinder P.Ω P.T)] Function.uncurry p) :
    EqOn w z (Icc 0 P.T) := by
  have hμ : volume.restrict (cylinder P.Ω P.T) =
      (volume.restrict (Ioo 0 P.T)).prod (volume.restrict P.Ω) := by
        rw [Measure.prod_restrict]
        rfl
  rw [hμ] at he
  have hqp : sourceTerm P ε y u q =ᵐ[volume.restrict (uIoc 0 P.T)] sourceTerm P ε y u p := by
    rw [uIoc_of_le hT, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [Measure.ae_ae_of_ae_prod he] with t hxt
    unfold sourceTerm
    have hx : (∫ x in P.Ω, y t x * q t x) = ∫ x in P.Ω, y t x * p t x := by
      apply integral_congr_ae
      exact hxt.mono fun x hx => congrArg (y t x * ·) hx
    rw [hx]
  have hf := intervalIntegrable_sourceTerm (ε := ε) hT hd hu hy hp.1.1.1
  have hE := ((adjoint_iff_terminalEq ..).mp hq).2
  have hzw : TerminalEq P.M₀ P.T (sourceTerm P ε y u p) w := by
    have hsub := hqp.mono (fun t ht => congrArg (· - P.M₀ * w t) ht)
    refine ⟨hE.1.congr_ae hsub, fun t ht => (hE.2 t ht).trans ?_⟩
    apply intervalIntegral.integral_congr_ae_restrict
    apply ae_restrict_of_ae_restrict_of_subset _ hsub
    rw [uIoc_of_le ht.2, uIoc_of_le hT]
    exact Ioc_subset_Ioc_left ht.1
  have hz := (terminalEq_iff hT hf).mp ((adjoint_iff_terminalEq ..).mp hp).2
  exact ((terminalEq_iff hT hf).mp hzw).trans hz.symm

private noncomputable def timeMask (T δ t : ℝ) := Real.smoothTransition (T - δ - t)

private noncomputable def maskedTest {n : ℕ} {Ω : Set (Space n)} (ho : IsOpen Ω) (T : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (ψ : Test (spatialDomain ho)) : Test (terminalDomain ho T) := by
  let m (q : TimeSpace n) := timeMask T δ q.1
  have hm : ContDiff ℝ ∞ m := Real.smoothTransition.contDiff.comp (f := fun q : TimeSpace n =>
      T - δ - q.1) (by fun_prop)
  refine ⟨m * ψ, hm.mul ψ.contDiff, ψ.hasCompactSupport.mul_left, ?_⟩
  intro q hq
  refine ⟨?_, (ψ.tsupport_subset (tsupport_mul_subset_right hq)).2⟩
  have hm' := tsupport_mul_subset_left hq
  have hbound : tsupport m ⊆ {q : TimeSpace n | q.1 ≤ T - δ} := by
    apply closure_minimal _ (isClosed_le continuous_fst continuous_const)
    intro r hr
    change r.1 ≤ T - δ
    by_contra! hr'
    exact hr (Real.smoothTransition.zero_of_nonpos (by linarith))
  have ht := hbound hm'
  change q.1 ≤ T - δ at ht
  change q.1 < T
  linarith

private theorem masked_gradient {n : ℕ} {Ω : Set (Space n)} (ho : IsOpen Ω) (T : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (ψ : Test (spatialDomain ho)) (q : TimeSpace n) :
    spatialGradient (maskedTest ho T hδ ψ) q = timeMask T δ q.1 • spatialGradient ψ q := by
  rw [spatialGradient_apply, spatialGradient_apply]
  have hd := (ψ.contDiff.differentiable (by simp)).differentiableAt (x := q)
  have hx := hd.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
  change HasFDerivAt (fun x => ψ (q.1, x)) _ q.2 at hx
  have he := hx.const_mul (timeMask T δ q.1)
  change HasFDerivAt (fun x => maskedTest ho T hδ ψ (q.1, x)) _ q.2 at he
  rw [gradient, gradient, he.fderiv, hx.fderiv, map_smul]

-- Test the homogeneous equation against masked approximants to the energy pair itself.
private theorem homogeneous_pair_zero {n : ℕ} {M : Model n} (hM : M.Hypotheses) (u : Supply M.T)
    {w : EnergyL2 M.Ω M.T} (hw : w ∈ energySpace hM.isOpen_Ω M.T)
    (hz : ∀ φ : Test (terminalDomain hM.isOpen_Ω M.T), ⟪w, weakTest hM u φ⟫_ℝ = 0) : w = 0 := by
  have hwf := hom_unique hM u hw hz
  let μ : Measure (TimeSpace n) := volume.restrict (cylinder M.Ω M.T)
  obtain ⟨k₀, k₁, hk₀, hk⟩ := hM.k_bounds
  have hδ (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ q ∂μ, timeMask M.T δ q.1 * M.k q.2 * ‖w.snd q‖ ^ 2 = 0 := by
    let c (q : TimeSpace n) := timeMask M.T δ q.1 * M.k q.2
    have hc : MemLp (fun q => c q • w.snd q) 2 μ := by
      refine memLp_smul_of_bound (B := k₁) (Lp.memLp _) ?_ ?_
      · have hm : Continuous (fun q : TimeSpace n => timeMask M.T δ q.1) :=
          Real.smoothTransition.continuous.comp (continuous_const.sub continuous_fst)
        exact (hm.measurable.mul (hM.measurable_k.comp measurable_snd)).aestronglyMeasurable
      · filter_upwards [ae_cylinder hM.isOpen_Ω M.T] with q hq
        obtain ⟨hlo, hhi⟩ := hk q.2 hq.2
        change |timeMask M.T δ q.1 * M.k q.2| ≤ k₁
        rw [timeMask, abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
          (hk₀.le.trans hlo))]
        exact (mul_le_of_le_one_left (hk₀.le.trans hlo) (Real.smoothTransition.le_one _)).trans hhi
    let D := hc.toLp _
    have hcD : (D : TimeSpace n → Space n) =ᵐ[μ] fun q => c q • w.snd q := hc.coeFn_toLp
    have htest (ψ : Test (spatialDomain hM.isOpen_Ω)) :
        ⟪D, (testEnergy M.Ω M.T _ ψ).snd⟫_ℝ = 0 := by
      let φ := maskedTest hM.isOpen_Ω M.T hδ ψ
      have hh := hz φ
      rw [WithLp.prod_inner_apply] at hh
      change ⟪w.fst, (weakTest hM u φ).fst⟫_ℝ + ⟪w.snd, (weakTest hM u φ).snd⟫_ℝ = 0 at hh
      rw [hwf, inner_zero_left, zero_add] at hh
      apply Eq.trans _ hh
      rw [L2.inner_def, L2.inner_def]
      have hφ : ⇑(weakTest hM u φ).snd =ᵐ[μ] fun q => M.k q.2 • spatialGradient φ q :=
        (memLp_weightedGradient hM φ).coeFn_toLp
      apply integral_congr_ae
      filter_upwards [hcD, hφ, testEnergy_snd_ae ψ] with q hd hf hg
      rw [hd, hf, hg, real_inner_smul_right, real_inner_smul_left, masked_gradient,
        real_inner_smul_right]
      dsimp only [c]
      ring
    have hclosed : IsClosed {w' : EnergyL2 M.Ω M.T | ⟪D, w'.snd⟫_ℝ = 0} :=
      isClosed_eq (continuous_const.inner (WithLp.sndL 2 ℝ _ _).continuous) continuous_const
    have hs0 : ((testEnergy M.Ω M.T (spatialDomain hM.isOpen_Ω)).range : Set _) ⊆
        {w' : EnergyL2 M.Ω M.T | ⟪D, w'.snd⟫_ℝ = 0} := by
      rintro _ ⟨ψ, rfl⟩
      exact htest ψ
    have he : ⟪D, w.snd⟫_ℝ = 0 := (closure_minimal hs0 hclosed) hw
    have hI := L2.integrable_inner (𝕜 := ℝ) D w.snd
    have hnn : ∀ᵐ q ∂μ, 0 ≤ ⟪D q, w.snd q⟫_ℝ := by
      filter_upwards [hcD, ae_cylinder hM.isOpen_Ω M.T] with q hd hq
      rw [hd, real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (hk₀.le.trans (hk _ hq.2).1))
        (sq_nonneg _)
    have hz' := (integral_eq_zero_iff_of_nonneg_ae hnn hI).1 (he : (∫ q, ⟪D q, w.snd q⟫_ℝ ∂μ) = 0)
    filter_upwards [hcD, hz'] with q hd hq
    simpa only [hd, real_inner_smul_left, real_inner_self_eq_norm_sq, Pi.zero_apply, c] using hq
  have hs : w.snd = 0 := by
    apply Lp.ext
    filter_upwards [ae_all_iff.mpr (fun j : ℕ => hδ (1 / (j + 1)) (by positivity)),
      ae_cylinder hM.isOpen_Ω M.T, Lp.coeFn_zero (E := Space n) (p := 2) (μ := μ)] with q hh hq h0
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / (M.T - q.1))
    have hpos := sub_pos.mpr hq.1.2
    have hj' : 1 / ((j : ℝ) + 1) < M.T - q.1 := (div_lt_iff₀ (by positivity)).mpr (by
      have := (div_lt_iff₀ hpos).mp hj
      nlinarith)
    have hm : 0 < timeMask M.T (1 / (j + 1)) q.1 := Real.smoothTransition.pos_of_pos (by linarith)
    have hk' := hk₀.trans_le (hk _ hq.2).1
    have hnorm := (mul_eq_zero.mp (hh j)).resolve_left (mul_pos hm hk').ne'
    rw [h0]
    simpa using hnorm
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  exact Prod.ext hwf hs

private theorem reflect_time_mp (T : ℝ) : MeasurePreserving (fun t => T - t)
    (volume.restrict (Ioo 0 T)) (volume.restrict (Ioo 0 T)) := by
  simpa only [preimage_const_sub_Ioo, sub_self, sub_zero] using
    ((volume : Measure ℝ).measurePreserving_sub_left T).restrict_preimage
      (measurableSet_Ioo (a := 0) (b := T))

private noncomputable def flipTime {n : ℕ} (T : ℝ) : TimeSpace n ≃ₜ TimeSpace n :=
  (Homeomorph.subLeft T).prodCongr (Homeomorph.refl _)

private theorem flip_mp {n : ℕ} (Ω : Set (Space n)) (T : ℝ) :
    MeasurePreserving (flipTime T) (volume.restrict (cylinder Ω T)) (volume.restrict
      (cylinder Ω T)) := by
  have hμ : volume.restrict (cylinder Ω T) =
      (volume.restrict (Ioo 0 T)).prod (volume.restrict Ω) := by
    rw [Measure.prod_restrict]
    rfl
  rw [hμ]
  exact (reflect_time_mp T).prod (MeasurePreserving.id _)

private theorem reflect_test {n : ℕ} (T : ℝ) {S : Set (TimeSpace n)} {φ : ℝ → Space n → ℝ}
    (hφ : IsTestFunction S φ) : IsTestFunction (flipTime T ⁻¹' S) (fun t x => φ (T - t) x) := by
  change ContDiff ℝ ∞ (Function.uncurry φ ∘ flipTime T) ∧
    HasCompactSupport (Function.uncurry φ ∘ flipTime T) ∧ tsupport
      (Function.uncurry φ ∘ flipTime T) ⊆ _
  refine ⟨hφ.1.comp ?_, hφ.2.1.comp_homeomorph _, ?_⟩
  · change ContDiff ℝ ∞ (fun q : TimeSpace n => (T - q.1, q.2))
    fun_prop
  · rw [tsupport_comp_eq_preimage]
    exact preimage_mono hφ.2.2

private theorem reflect_energy {n : ℕ} {Ω : Set (Space n)} {T : ℝ}
    {p : ℝ → Space n → ℝ} {k : ℝ → Space n → Space n} (h : IsDirichletEnergy Ω T p k) :
    IsDirichletEnergy Ω T (fun t x => p (T - t) x) (fun t x => k (T - t) x) := by
  obtain ⟨hp, hk, φ, ht, hd⟩ := h
  refine ⟨hp.comp_measurePreserving (flip_mp Ω T), hk.comp_measurePreserving (flip_mp Ω T),
    fun j t x => φ j (T - t) x, fun j => reflect_test T (ht j), ?_⟩
  have he (j : ℕ) := (flip_mp Ω T).integral_comp (flipTime T).toMeasurableEquiv.measurableEmbedding
    (fun q : TimeSpace n => (φ j q.1 q.2 - p q.1 q.2) ^ 2 + ‖gradient (φ j q.1) q.2 -
      k q.1 q.2‖ ^ 2)
  exact hd.congr (fun j => (he j).symm)

private noncomputable abbrev shiftModel {n : ℕ} (M : Model n) (a : ℝ) : Model n :=
  { M with d := fun s => M.d (s + a), sThreshold := M.sThreshold - a }

private theorem shift_hypotheses {n : ℕ} {M : Model n} (hM : M.Hypotheses) (a : ℝ) :
    (shiftModel M a).Hypotheses := by
  refine { hM with growth_sign := ?_, lipschitzOnWith_d := ?_ }
  · intro s hs
    have h := hM.growth_sign (s + a) (fun he => hs (by change s = M.sThreshold - a; linarith))
    change M.d (s + a) * (s - (M.sThreshold - a)) < 0
    rwa [show s - (M.sThreshold - a) = s + a - M.sThreshold by ring]
  · intro r
    obtain ⟨L, hL⟩ := hM.lipschitzOnWith_d (r + |a|)
    refine ⟨L, ?_⟩
    have hmap : MapsTo (· + a) (Icc (-r) r) (Icc (-(r + |a|)) (r + |a|)) := by
      intro s hs
      exact ⟨by linarith [hs.1, neg_abs_le a], by linarith [hs.2, le_abs_self a]⟩
    intro s hs t ht
    simpa [shiftModel, edist_add_right] using hL (hmap hs) (hmap ht)

-- The reflected concentration begins at the terminal concentration; subtract it to regain zero
-- initial data.
private theorem reflect_coefficient {n : ℕ} {M : Model n} (hM : M.Hypotheses) {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 M.T))) :
    let s := drugConcentration M.M₀ u
    ∃ v : Supply M.T, ∀ t ∈ Icc 0 M.T,
      (shiftModel M (s M.T)).d (drugConcentration M.M₀ v t) = M.d (s (M.T - t)) := by
  intro s
  let T := M.T
  let m := M.M₀
  let w (t : ℝ) := s (T - t) - s T
  let f (t : ℝ) := 2 * m * s (T - t) - m * s T - u (T - t)
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := restrict_interval_finite T
  have ht : 0 ≤ T := hM.T_pos.le
  have hui : IntegrableOn u (Icc 0 T) := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]; exact hu.integrable (by norm_num)
  have hs : ContinuousOn s (Icc 0 T) := continuousOn_drugConcentration ht hui
  have hsm : MemLp s 2 (volume.restrict (Ioo 0 T)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hs
    exact MemLp.of_bound ((hs.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
      ((ae_restrict_mem measurableSet_Ioo).mono fun t h => hC t (Ioo_subset_Icc_self h))
  have hf : MemLp f 2 (volume.restrict (Ioo 0 T)) :=
    (((hsm.comp_measurePreserving (reflect_time_mp T)).const_mul (2 * m)).sub
      (memLp_const (m * s T))).sub (hu.comp_measurePreserving (reflect_time_mp T))
  have hfi : IntegrableOn f (Icc 0 T) := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]; exact hf.integrable (by norm_num)
  let A := (-m) • ContinuousLinearMap.id ℝ ℝ
  let B := ContinuousLinearMap.id ℝ ℝ
  let a := fun t => A (s t) + B (u t)
  obtain ⟨hai, he⟩ := (isSolution_iff_integral ht hui).mp (isSolution_drugConcentration
    (M₀ := m) ht hui)
  have ha : IntervalIntegrable a volume 0 T := hai
  have hR (t : ℝ) : A (w t) + B (f t) = -a (T - t) := by
    simp [A, B, w, f, a]
    ring
  have hw : IsSolution A B 0 T f 0 w := by
    apply (isSolution_iff_integral ht hfi).mpr
    simp only [hR, zero_add, intervalIntegral.integral_neg]
    refine ⟨?_, fun t ht' => ?_⟩
    · have hh : IntervalIntegrable (fun r => a (T - r)) volume 0 T := by
        simpa using (ha.comp_sub_left T).symm
      exact hh.neg
    rw [intervalIntegral.integral_comp_sub_left a, sub_zero]
    have ht'' : T - t ∈ Icc 0 T := ⟨sub_nonneg.mpr ht'.2, sub_le_self _ ht'.1⟩
    have hi := ha.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le ht] : T -
        t ∈ uIcc 0 T))
    have he' (r : ℝ) (hr : r ∈ Icc 0 T) : s r = ∫ τ in 0..r, a τ := by
      simpa only [zero_add] using he r hr
    dsimp only [w]
    rw [he' _ ht'', he' _ ⟨ht, le_rfl⟩, ← intervalIntegral.integral_interval_sub_left ha hi]
    ring
  refine ⟨hf.toLp f, fun t ht' => ?_⟩
  have h := eqOn_drugConcentration ht hfi hw ht'
  have hv := concentrationEval_eq hM.M₀_pos.le ht' (Lp.memLp (hf.toLp f))
  rw [Lp.toLp_coeFn, concentrationEval_eq hM.M₀_pos.le ht' hf] at hv
  change M.d (drugConcentration m (hf.toLp f) t + s T) = _
  rw [← hv, ← h]
  simp [w, T]

private noncomputable def packEnergy {n : ℕ} {Ω : Set (Space n)} {T : ℝ}
    {p : ℝ → Space n → ℝ} {k : ℝ → Space n → Space n} (h : IsDirichletEnergy Ω T p k) :
    EnergyL2 Ω T := WithLp.toLp 2 (h.1.toLp _, h.2.1.toLp _)

private theorem packEnergy_mem {n : ℕ} {Ω : Set (Space n)} (ho : IsOpen Ω) {T : ℝ}
    {p : ℝ → Space n → ℝ} {k : ℝ → Space n → Space n} (h : IsDirichletEnergy Ω T p k) :
    packEnergy h ∈ energySpace ho T := by
  apply (energySpace_iff ho _).mpr
  obtain ⟨φ, hφ, ht⟩ := h.2.2
  refine ⟨Lp.memLp _, Lp.memLp _, φ, hφ, ht.congr fun j => integral_congr_ae ?_⟩
  filter_upwards [h.1.coeFn_toLp, h.2.1.coeFn_toLp] with q ha hb
  change (φ j q.1 q.2 - p q.1 q.2) ^ 2 + _ = (φ j q.1 q.2 - h.1.toLp _ q) ^ 2 +
    ‖gradient (φ j q.1) q.2 - h.2.1.toLp _ q‖ ^ 2
  rw [ha, hb]
  rfl

-- Reflection carries each adjoint solution to the same forward weak equation with distributed load.
private theorem reflected_equation {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    {u : ℝ → ℝ} {y p : ℝ → Space n → ℝ} {k : ℝ → Space n → Space n}
    (hy : MemLp (Function.uncurry y) 2 (volume.restrict (cylinder M.Ω M.T)))
    (hp : IsBackwardWeakSolution M.Ω M.k (fun t => M.d (drugConcentration M.M₀ u t))
      (fun t x => -y t x) M.T p k)
    {a : ℝ} (v : Supply M.T) (hc : ∀ t ∈ Icc 0 M.T,
      (shiftModel M a).d (drugConcentration M.M₀ v t) =
      M.d (drugConcentration M.M₀ u (M.T - t))) (φ : Test (terminalDomain hM.isOpen_Ω M.T)) :
    ⟪packEnergy (reflect_energy hp.1), weakTest (M := shiftModel M a)
      (shift_hypotheses hM a) v φ⟫_ℝ =
      -(∫ q in cylinder M.Ω M.T, y (M.T - q.1) q.2 * φ q) := by
  let Z := packEnergy (reflect_energy hp.1)
  let N := shiftModel M a
  let μ : Measure (TimeSpace n) := volume.restrict (cylinder M.Ω M.T)
  let ψ (t : ℝ) (x : Space n) := φ (M.T - t, x)
  have htest : IsTestFunction (Ioi 0 ×ˢ M.Ω) ψ := by
    have h := reflect_test M.T (show IsTestFunction (Iio M.T ×ˢ M.Ω) (fun t x => φ (t, x)) from
      ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩)
    refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
    intro q hq
    change M.T - q.1 < M.T ∧ q.2 ∈ M.Ω at hq
    exact ⟨by simpa using hq.1, hq.2⟩
  have hψ (t : ℝ) (x : Space n) : deriv (fun r => ψ r x) t = -deriv (fun r => φ (r, x))
      (M.T - t) := by
    have hφ := (φ.contDiff.differentiable (by simp)).comp (differentiable_id.prodMk
        (differentiable_const x))
    change Differentiable ℝ (fun r => φ (r, x)) at hφ
    simpa [ψ, Function.comp_def] using (((hφ _).hasDerivAt).comp t
      ((hasDerivAt_id t).const_sub M.T)).deriv
  have hweak := hp.2 ψ htest
  let F (q : TimeSpace n) := p q.1 q.2 * deriv (fun t => ψ t q.2) q.1 +
      M.k q.2 * inner ℝ (k q.1 q.2) (gradient (ψ q.1) q.2) -
      M.d (drugConcentration M.M₀ u q.1) * p q.1 q.2 * ψ q.1 q.2 - (-y q.1 q.2) * ψ q.1 q.2
  have hchange := (flip_mp M.Ω M.T).integral_comp
      (flipTime M.T).toMeasurableEquiv.measurableEmbedding F
  have hzero : (∫ q, F (flipTime M.T q) ∂μ) = 0 := hchange.trans hweak
  let Y (q : TimeSpace n) := y (M.T - q.1) q.2 * φ q
  have hY : Integrable Y μ := (hy.comp_measurePreserving (flip_mp M.Ω M.T)).integrable_mul
      (test_memLp φ)
  let W := weakTest (shift_hypotheses hM a) v φ
  let J (q : TimeSpace n) := ⟪Z.fst q, W.fst q⟫_ℝ + ⟪Z.snd q, W.snd q⟫_ℝ
  have h₁ := L2.integrable_inner (𝕜 := ℝ) Z.fst W.fst
  have h₂ := L2.integrable_inner (𝕜 := ℝ) Z.snd W.snd
  have hj : ⟪Z, W⟫_ℝ = ∫ q, J q ∂μ := by
    rw [WithLp.prod_inner_apply]
    exact (integral_add h₁ h₂).symm
  apply eq_neg_iff_add_eq_zero.mpr
  change ⟪Z, W⟫_ℝ + (∫ q, Y q ∂μ) = 0
  have hJ : Integrable J μ := h₁.add h₂
  rw [hj, ← integral_add hJ hY]
  apply Eq.trans (integral_congr_ae ?_) hzero
  have hW : ⇑W.fst =ᵐ[μ] fun q => -timeDerivative φ q - N.d (drugConcentration N.M₀ v q.1) * φ q :=
    ((test_memLp (timeDerivative φ)).neg.sub (memLp_reaction
      (shift_hypotheses hM a) v φ)).coeFn_toLp
  have hW' : ⇑W.snd =ᵐ[μ] fun q => N.k q.2 • spatialGradient φ q :=
    (memLp_weightedGradient (shift_hypotheses hM a) φ).coeFn_toLp
  have hZ : ⇑Z.fst =ᵐ[μ] fun q => p (M.T - q.1) q.2 := (reflect_energy hp.1).1.coeFn_toLp
  have hZ' : ⇑Z.snd =ᵐ[μ] fun q => k (M.T - q.1) q.2 := (reflect_energy hp.1).2.1.coeFn_toLp
  filter_upwards [hW, hW', hZ, hZ', ae_cylinder hM.isOpen_Ω M.T] with q h₁ h₂ h₃ h₄ hq
  change J q + Y q = F (M.T - q.1, q.2)
  dsimp only [J, Y, F, Prod.fst, Prod.snd]
  rw [h₁, h₂, h₃, h₄, hψ, real_inner_smul_right, Real.inner_apply, timeDerivative_apply,
    spatialGradient_apply]
  dsimp only [ψ]
  simp only [sub_sub_cancel]
  rw [show N.d (drugConcentration N.M₀ v q.1) = _ from hc _ (Ioo_subset_Icc_self hq.1)]
  change _ + M.k _ * _ + _ = _
  ring

private theorem spatial_pair_unique {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    {u : ℝ → ℝ} {y p q : ℝ → Space n → ℝ} {k l : ℝ → Space n → Space n}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 M.T)))
    (hy : MemLp (Function.uncurry y) 2 (volume.restrict (cylinder M.Ω M.T)))
    (hp : IsBackwardWeakSolution M.Ω M.k (fun t => M.d (drugConcentration M.M₀ u t))
      (fun t x => -y t x) M.T p k)
    (hq : IsBackwardWeakSolution M.Ω M.k (fun t => M.d (drugConcentration M.M₀ u t))
      (fun t x => -y t x) M.T q l) :
    Function.uncurry p =ᵐ[volume.restrict (cylinder M.Ω M.T)] Function.uncurry q ∧
    Function.uncurry k =ᵐ[volume.restrict (cylinder M.Ω M.T)] Function.uncurry l := by
  let a := drugConcentration M.M₀ u M.T
  obtain ⟨v, hv⟩ := reflect_coefficient hM hu
  let N := shiftModel M a
  have hN : N.Hypotheses := shift_hypotheses hM a
  let P := packEnergy (reflect_energy hp.1)
  let Q := packEnergy (reflect_energy hq.1)
  have he : P = Q := by
    apply sub_eq_zero.mp
    apply homogeneous_pair_zero hN v (w := P - Q) ((energySpace hM.isOpen_Ω M.T).sub_mem
      (packEnergy_mem hM.isOpen_Ω _) (packEnergy_mem hM.isOpen_Ω _))
    intro φ
    rw [inner_sub_left, sub_eq_zero]
    exact (reflected_equation hM hy hp v hv φ).trans (reflected_equation hM hy hq v hv φ).symm
  constructor
  · have hpr : ⇑P.fst =ᵐ[volume.restrict (cylinder M.Ω M.T)] Function.uncurry p ∘ flipTime M.T :=
      (reflect_energy hp.1).1.coeFn_toLp
    have hqr : ⇑Q.fst =ᵐ[volume.restrict (cylinder M.Ω M.T)] Function.uncurry q ∘ flipTime M.T :=
      (reflect_energy hq.1).1.coeFn_toLp
    rw [he] at hpr
    have h := (flip_mp M.Ω M.T).quasiMeasurePreserving.ae_eq_comp (hpr.symm.trans hqr)
    filter_upwards [h] with r hr
    change p (M.T - (M.T - r.1)) r.2 = q (M.T - (M.T - r.1)) r.2 at hr
    change p r.1 r.2 = q r.1 r.2
    simpa using hr
  · have hpr : ⇑P.snd =ᵐ[volume.restrict (cylinder M.Ω M.T)] Function.uncurry k ∘ flipTime M.T :=
      (reflect_energy hp.1).2.1.coeFn_toLp
    have hqr : ⇑Q.snd =ᵐ[volume.restrict (cylinder M.Ω M.T)] Function.uncurry l ∘ flipTime M.T :=
      (reflect_energy hq.1).2.1.coeFn_toLp
    rw [he] at hpr
    have h := (flip_mp M.Ω M.T).quasiMeasurePreserving.ae_eq_comp (hpr.symm.trans hqr)
    filter_upwards [h] with r hr
    change k (M.T - (M.T - r.1)) r.2 = l (M.T - (M.T - r.1)) r.2 at hr
    change k r.1 r.2 = l r.1 r.2
    simpa using hr

-- Differentiation along a line of continuous profiles.

-- A scalar C¹ function acts differentiably along affine lines of continuous profiles on a compact
-- interval.
private theorem profile_derivative {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (a v : C(K, ℝ)) {d d' : ℝ → ℝ} (hd : ∀ s, HasDerivAt d (d' s) s) (hc : Continuous d') :
    let f := fun r : ℝ => (⟨fun t => d (a t + r * v t), (continuous_iff_continuousAt.mpr
      (fun s => (hd s).continuousAt)).comp (a.continuous.add (v.continuous.const_mul r))⟩ : C(K, ℝ))
    let df : C(K, ℝ) := ⟨fun t => d' (a t) * v t, (hc.comp a.continuous).mul v.continuous⟩
    HasDerivAt f df 0 := by
  intro f df
  let D (r : ℝ) : C(K, ℝ) := ⟨fun t => d' (a t + r * v t) * v t, by fun_prop⟩
  have hD : Continuous D := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : ℝ × K => d' (a q.2 + q.1 * v q.2) * v q.2)
    fun_prop
  have he : f = fun r => f 0 + ∫ s in (0 : ℝ)..r, D s := by
    funext r
    ext t
    let L := ContinuousMap.evalCLM ℝ (M := ℝ) t
    have h := L.intervalIntegral_comp_comm (hD.intervalIntegrable (μ := volume) 0 r)
    have hh (z : ℝ) : HasDerivAt (fun r => d (a t + r * v t)) (D z t) z := by
      simpa only [D, ContinuousMap.coe_mk, one_mul, Function.comp_def] using
        (hd _).comp z (((hasDerivAt_id' z).mul_const _).const_add _)
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hh z)
      ((L.continuous.comp hD).intervalIntegrable 0 r)
    change d (a t + r * v t) = d (a t + 0 * v t) + L (∫ s in (0 : ℝ)..r, D s)
    rw [← h]
    change _ = _ + ∫ x in (0 : ℝ)..r, D x t
    linarith only [e]
  have hprimitive := intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable 0 0)
    (hD.stronglyMeasurable.stronglyMeasurableAtFilter) (hD.continuousAt (x := 0))
  have hzero : D 0 = df := by ext t; simp [D, df]
  exact (he.symm ▸ ((hprimitive.const_add (f 0)).congr_deriv hzero))

-- An affine fixed-point equation can be differentiated directly at a zero of its linear
-- coefficient.
private theorem derivative_of_feedback {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {A : ℝ → H →L[ℝ] H} {dA : H →L[ℝ] H} {x : ℝ → H}
    (hA : HasDerivAt A dA 0) (hA₀ : A 0 = 0) (hx : ∀ t, x t - x 0 = A t (x t)) :
    HasDerivAt x (dA (x 0)) 0 := by
  have hzero : Tendsto (fun t => ‖A t‖) (𝓝 0) (𝓝 0) := by
    simpa [hA₀] using hA.continuousAt.norm.tendsto
  have hb : ∀ᶠ t in 𝓝 0, ‖x t‖ ≤ 2 * ‖x 0‖ := by
    filter_upwards [hzero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have hnorm := (A t).le_opNorm (x t)
    rw [← hx] at hnorm
    have htri := norm_sub_norm_le (x t) (x 0)
    nlinarith only [hnorm, htri, mul_nonneg (le_of_lt (sub_pos.mpr ht)) (norm_nonneg (x t))]
  have hc : Tendsto x (𝓝 0) (𝓝 (x 0)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_
      (by simpa using hzero.mul_const (2 * ‖x 0‖))
    filter_upwards [hb] with t ht
    rw [dist_eq_norm, hx]
    exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have hD := hA.tendsto_slope_zero
  simp only [zero_add, hA₀, sub_zero] at hD
  have happ : Continuous (fun p : (H →L[ℝ] H) × H => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
  have hprod := happ.continuousAt.tendsto.comp (hD.prodMk_nhds (hc.mono_left nhdsWithin_le_nhds))
  simpa only [Function.comp_def, zero_add, hx, smul_apply] using hprod

-- Time-dependent multipliers on the state space.

private theorem memLp_profile {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K]
    [BorelSpace K] [MeasurableSpace X] {μ : Measure X} {proj : X → K} (hproj : Measurable proj)
      (f : C(K, ℝ)) :
    MemLp (f ∘ proj) ⊤ μ := memLp_top_of_bound
      (f.continuous.measurable.comp hproj).aestronglyMeasurable _
      (ae_of_all _ (fun x => f.norm_coe_le_norm (proj x)))

private noncomputable def profileLinf {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K]
    [BorelSpace K] [MeasurableSpace X] (μ : Measure X) {proj : X → K}
      (hproj : Measurable proj) : C(K, ℝ) →L[ℝ] Lp ℝ ⊤ μ := by
  let A : C(K, ℝ) →ₗ[ℝ] Lp ℝ ⊤ μ := {
    toFun := fun f => (memLp_profile hproj f).toLp _
    map_add' := fun f g => MemLp.toLp_add (memLp_profile hproj f) (memLp_profile hproj g)
    map_smul' := fun c f => MemLp.toLp_const_smul c (memLp_profile hproj f) }
  refine A.mkContinuous 1 (fun f => ?_)
  change ‖(memLp_profile hproj f).toLp _‖ ≤ _
  rw [one_mul, Lp.norm_toLp, eLpNorm_exponent_top (memLp_profile hproj f).aestronglyMeasurable]
  exact (ENNReal.toReal_le_toReal (eLpNorm_exponent_top
    (memLp_profile hproj f).aestronglyMeasurable ▸
    (memLp_profile (μ := μ) hproj f).eLpNorm_lt_top.ne) ENNReal.ofReal_ne_top).mpr
    (eLpNormEssSup_le_of_ae_bound (ae_of_all _ (fun x => f.norm_coe_le_norm (proj x)))) |>.trans_eq
    (ENNReal.toReal_ofReal (norm_nonneg f))

private noncomputable def profileMultiplier {K X : Type*} [TopologicalSpace K]
    [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] [MeasurableSpace X] (μ : Measure X) {proj : X → K} (hproj : Measurable proj) :
    C(K, ℝ) →L[ℝ] Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ 2 2).comp (profileLinf μ hproj)

private theorem profileMultiplier_ae {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K]
    [BorelSpace K] [MeasurableSpace X] (μ : Measure X) {proj : X → K} (hproj : Measurable proj)
    (f : C(K, ℝ)) (z : Lp ℝ 2 μ) :
    ⇑(profileMultiplier μ hproj f z) =ᵐ[μ] fun q => f (proj q) * z q := by
  have ha : ⇑(profileLinf μ hproj f) =ᵐ[μ] f ∘ proj := (memLp_profile hproj f).coeFn_toLp
  exact ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (profileLinf μ hproj f) z).trans
    (ha.mono fun q hq => congrArg (· * z q) hq)

private noncomputable abbrev Profile (T : ℝ) := C(Icc 0 T, ℝ)

private noncomputable def supplyProfile {m T : ℝ} (hT : 0 ≤ T) (u : Supply T) : Profile T :=
  ⟨fun t => drugConcentration m u t, continuousOn_iff_continuous_domRestrict.mp
    (continuous_supplyConcentration hT u)⟩

private theorem supplyProfile_affine {m T : ℝ} (hm : 0 ≤ m) (hT : 0 ≤ T) (u v : Supply T) (r : ℝ) :
    supplyProfile (m := m) hT (u + r • v) = supplyProfile (m := m) hT u +
      r • supplyProfile (m := m) hT v := by
  ext t
  have he (w : Supply T) : drugConcentration m w t = concentrationEval hm T t w := by
    simpa only [Lp.toLp_coeFn] using (concentrationEval_eq hm t.property (Lp.memLp w)).symm
  change drugConcentration m _ t = drugConcentration m u t + r • drugConcentration m v t
  simp only [he, map_add, map_smul]

-- Differentiating the weak state equation.

private theorem forced_unique {n : ℕ} {M : Model n} (hM : M.Hypotheses) (u : Supply M.T)
    {f z z' : EnergyL2 M.Ω M.T} (h : Forced hM u f z) (h' : Forced hM u f z') : z = z' := by
  apply sub_eq_zero.mp
  apply homogeneous_pair_zero hM u ((energySpace hM.isOpen_Ω M.T).sub_mem h.1 h'.1)
  intro φ
  rw [inner_sub_left, h.2, h'.2, sub_self]

private theorem exists_response {n : ℕ} {M : Model n} (hM : M.Hypotheses) (u : Supply M.T) :
    ∃ S : EnergyL2 M.Ω M.T →L[ℝ] EnergyL2 M.Ω M.T, ∀ f, Forced hM u f (S f) := by
  obtain ⟨C, -, hs⟩ := forced_solve hM u
  choose s h hb using hs
  let S : EnergyL2 M.Ω M.T →ₗ[ℝ] EnergyL2 M.Ω M.T := {
    toFun := s
    map_add' := fun f g => forced_unique hM u (h _) ⟨(energySpace hM.isOpen_Ω M.T).add_mem
      (h f).1 (h g).1,
      fun φ => by rw [inner_add_left, inner_add_left, (h f).2, (h g).2]⟩
    map_smul' := fun r f => forced_unique hM u (h _) ⟨(energySpace hM.isOpen_Ω M.T).smul_mem r
      (h f).1,
      fun φ => by simp only [RingHom.id_apply, real_inner_smul_left, (h f).2]⟩ }
  exact ⟨S.mkContinuous C hb, h⟩

private def stateEq {n : ℕ} {M : Model n} (hM : M.Hypotheses) (u : Supply M.T)
    (z : EnergyL2 M.Ω M.T) : Prop :=
  z ∈ energySpace hM.isOpen_Ω M.T ∧ ∀ φ : Test (terminalDomain hM.isOpen_Ω M.T),
    ⟪z, weakTest hM u φ⟫_ℝ = ∫ x in M.Ω, M.y₀ x * φ (0, x)

private theorem exists_packed_state {n : ℕ} {M : Model n} (hM : M.Hypotheses) (u : Supply M.T) :
    ∃ z, stateEq hM u z := by
  obtain ⟨_, hb⟩ := exists_stateL2 hM (norm_nonneg u)
  obtain ⟨z, hz, -, he⟩ := hb u le_rfl
  exact ⟨z, hz, he⟩

private theorem unpack_state {n : ℕ} {M : Model n} (hM : M.Hypotheses) {u : Supply M.T}
    {z : EnergyL2 M.Ω M.T}
    (hz : stateEq hM u z) : M.IsState u (fun t x => z.fst (t, x)) (fun t x => z.snd (t, x)) := by
  refine ⟨(energySpace_iff hM.isOpen_Ω z).mp hz.1, fun φ hφ => ?_⟩
  let ψ : Test (terminalDomain hM.isOpen_Ω M.T) := ⟨_, hφ.1, hφ.2.1, hφ.2.2⟩
  simpa only [weakTest_eq_integral, show ∀ q, ψ q = φ q.1 q.2 from fun _ => rfl] using hz.2 ψ

private theorem from_raw_state {n : ℕ} {M : Model n} (hM : M.Hypotheses) {y : ℝ → Space n → ℝ}
    {g : ℝ → Space n → Space n} {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo 0 M.T)))
    (h : M.IsState u y g) : stateEq hM (hu.toLp u) (packEnergy h.1) := by
  refine ⟨packEnergy_mem hM.isOpen_Ω h.1, fun φ => ?_⟩
  rw [weakTest_eq_integral, ← h.2 (fun t x => φ (t, x)) ⟨φ.contDiff, φ.hasCompactSupport,
    φ.tsupport_subset⟩]
  apply integral_congr_ae
  filter_upwards [h.1.1.coeFn_toLp, h.1.2.1.coeFn_toLp, ae_cylinder hM.isOpen_Ω M.T] with q hy hg hq
  have he := concentrationEval_eq hM.M₀_pos.le (Ioo_subset_Icc_self hq.1) (Lp.memLp (hu.toLp u))
  rw [Lp.toLp_coeFn, concentrationEval_eq hM.M₀_pos.le (Ioo_subset_Icc_self hq.1) hu] at he
  change (packEnergy h.1).fst q = y q.1 q.2 at hy
  change (packEnergy h.1).snd q = g q.1 q.2 at hg
  simp only [hy, hg, ← he]

private noncomputable def scalarLoad {n : ℕ} (Ω : Set (Space n))
    (T : ℝ) : ScalarL2 Ω T →L[ℝ] EnergyL2 Ω T :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ _ _)

private theorem load_inner {n : ℕ} {Ω : Set (Space n)} {T : ℝ} (f : ScalarL2 Ω T)
    (w : EnergyL2 Ω T) :
    ⟪scalarLoad Ω T f, w⟫_ℝ = ⟪f, w.fst⟫_ℝ := by rw [WithLp.prod_inner_apply]; simp [scalarLoad]

private noncomputable def coeffMul {n : ℕ} {M : Model n} (hM : M.Hypotheses) :
    Profile M.T →L[ℝ] ScalarL2 M.Ω M.T →L[ℝ] ScalarL2 M.Ω M.T :=
  profileMultiplier _ ((continuous_projIcc (a := 0) (b := M.T) (h :=
    hM.T_pos.le)).measurable.comp measurable_fst)

private theorem coeffMul_ae {n : ℕ} {M : Model n} (hM : M.Hypotheses) (c : Profile M.T)
    (z : ScalarL2 M.Ω M.T) :
    ⇑(coeffMul hM c z) =ᵐ[volume.restrict (cylinder M.Ω M.T)] fun q =>
      c (projIcc 0 M.T hM.T_pos.le q.1) * z q :=
  profileMultiplier_ae ..

private theorem force_difference {n : ℕ} {M : Model n} (hM : M.Hypotheses) {u v : Supply M.T}
    {z w : EnergyL2 M.Ω M.T} (hu : stateEq hM u z) (hv : stateEq hM v w) {c : Profile M.T}
    (hc : ∀ t : Icc 0 M.T, c t = M.d (drugConcentration M.M₀ v t) -
      M.d (drugConcentration M.M₀ u t)) :
    Forced hM u (scalarLoad M.Ω M.T (coeffMul hM c w.fst)) (w - z) := by
  refine ⟨(energySpace hM.isOpen_Ω M.T).sub_mem hv.1 hu.1, fun φ => ?_⟩
  rw [inner_sub_left, hu.2, ← hv.2 φ, ← inner_sub_right, load_inner]
  let A := weakTest hM u φ
  let B := weakTest hM v φ
  change ⟪w, A - B⟫_ℝ = _
  rw [WithLp.prod_inner_apply]
  change ⟪w.fst, A.fst - B.fst⟫_ℝ + ⟪w.snd, A.snd - B.snd⟫_ℝ = _
  rw [show A.snd = B.snd from rfl, sub_self, inner_zero_right, add_zero, L2.inner_def, L2.inner_def]
  have he (j : Supply M.T) : ⇑(weakTest hM j φ).fst =ᵐ[volume.restrict (cylinder M.Ω M.T)]
      fun q => -timeDerivative φ q - M.d (drugConcentration M.M₀ j q.1) * φ q :=
    ((test_memLp (timeDerivative φ)).neg.sub (memLp_reaction hM j φ)).coeFn_toLp
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub A.fst B.fst, he u, he v, coeffMul_ae hM c w.fst, testEnergy_fst_ae φ,
    ae_cylinder hM.isOpen_Ω M.T] with q hab ha hb hw hφ hq
  have ht := Ioo_subset_Icc_self hq.1
  simp only [Real.inner_apply, hab, Pi.sub_apply, A, B, ha, hb, hw, hφ, projIcc_of_mem _ ht, hc]
  ring

private theorem state_curve_deriv {n : ℕ} {M : Model n} (hM : M.Hypotheses) (hd : ContDiff ℝ 1 M.d)
    {u v : Supply M.T} {z : ℝ → EnergyL2 M.Ω M.T} (hz : ∀ r, stateEq hM (u + r • v) (z r))
    {S : EnergyL2 M.Ω M.T →L[ℝ] EnergyL2 M.Ω M.T} (hS : ∀ f, Forced hM u f (S f)) :
    let a := supplyProfile (m := M.M₀) hM.T_pos.le u
    let b := supplyProfile (m := M.M₀) hM.T_pos.le v
    let c' : Profile M.T := ⟨fun t => deriv M.d (a t) * b t,
        (hd.continuous_deriv_one.comp a.continuous).mul b.continuous⟩
    HasDerivAt (fun r => (z r).fst) ((S (scalarLoad M.Ω M.T (coeffMul hM c' (z 0).fst))).fst)
      0 := by
  intro a b c'
  let c (r : ℝ) : Profile M.T := ⟨fun t => M.d (a t + r * b t), by fun_prop (disch :=
      exact hd.continuous)⟩
  have hdc : HasDerivAt c c' 0 := profile_derivative a b (fun s =>
      (hd.differentiable (by simp) s).hasDerivAt) hd.continuous_deriv_one
  let L := ((WithLp.fstL 2 ℝ _ _).comp S).comp (scalarLoad M.Ω M.T)
  let B := ((ContinuousLinearMap.compL ℝ _ _ _) L).comp (coeffMul hM)
  have h₀ : stateEq hM u (z 0) := by simpa using hz 0
  let A := fun r => B (c r - c 0)
  apply derivative_of_feedback (A := A) (dA := B c') ?_ ?_
  · intro r
    have hc (t : Icc 0 M.T) : (c r - c 0) t = M.d (drugConcentration M.M₀ (u +
        r • v : Supply M.T) t) - M.d (drugConcentration M.M₀ u t) := by
      have e := congrArg (fun g : Profile M.T => g t)
          (supplyProfile_affine hM.M₀_pos.le hM.T_pos.le u v r)
      change drugConcentration M.M₀ (u + r • v : Supply M.T) t = a t + r * b t at e
      change M.d (a t + r * b t) - M.d (a t + 0 * b t) = _
      rw [e, zero_mul, add_zero]
      rfl
    have he := forced_unique hM u (force_difference hM h₀ (hz r) hc) (hS _)
    exact congrArg WithLp.fst he
  · exact B.hasFDerivAt.comp_hasDerivAt 0 (hdc.sub_const (c 0))
  · simp [A]

-- First variations of the ceiling and floor penalties.

private noncomputable def profileIntegral {T : ℝ} (hT : 0 ≤ T) (l : ℝ) : Profile T →L[ℝ] ℝ := by
  let e := projIcc 0 T hT
  let μ := (volume : Measure ℝ).restrict (Ioo l T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hi (f : Profile T) : Integrable (fun t => f (e t)) μ := by
    exact (MemLp.of_bound (p := 1) ((f.continuous.comp
      continuous_projIcc).measurable.aestronglyMeasurable)
      ‖f‖ (ae_of_all _ (fun t => f.norm_coe_le_norm (e t)))).integrable le_rfl
  let I : Profile T →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ t, f (e t) ∂μ
    map_add' := fun f g => integral_add (hi f) (hi g)
    map_smul' := fun c f => integral_const_mul c _ }
  refine I.mkContinuous (μ.real univ) (fun f => ?_)
  exact (norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ (fun t =>
    f.norm_coe_le_norm (e t)))).trans_eq (mul_comm ..)

private theorem profileIntegral_eval {T l : ℝ} (hT : 0 ≤ T) (hl : 0 ≤ l) (g : Profile T) {f : ℝ → ℝ}
    (he : ∀ t : Icc 0 T, g t = f t) : profileIntegral hT l g = ∫ t in Ioo l T, f t := by
  change (∫ t in Ioo l T, g (projIcc 0 T hT t)) = _
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  change g (projIcc 0 T hT t) = f t
  rw [projIcc_of_mem hT (show t ∈ Icc 0 T from ⟨hl.trans ht.1.le, ht.2.le⟩)]
  exact he _

private theorem supply_cost_deriv {T m l : ℝ} (hT : 0 ≤ T) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (u v : Supply T) {d d' : ℝ → ℝ} (hd : ∀ s, HasDerivAt d (d' s) s) (hc : Continuous d') :
    HasDerivAt (fun r : ℝ => ∫ t in Ioo l T, d (drugConcentration m (u + r • v : Supply T) t))
      (∫ t in Ioo l T, d' (drugConcentration m u t) * drugConcentration m v t) 0 := by
  let a := supplyProfile (m := m) hT u
  let b := supplyProfile (m := m) hT v
  let H (r : ℝ) : Profile T := ⟨fun t => d (a t + r * b t), (continuous_iff_continuousAt.mpr
    (fun s => (hd s).continuousAt)).comp (a.continuous.add (b.continuous.const_mul r))⟩
  let D : Profile T := ⟨fun t => d' (a t) * b t, (hc.comp a.continuous).mul b.continuous⟩
  have h : HasDerivAt H D 0 := profile_derivative a b hd hc
  have hr (r : ℝ) : profileIntegral hT l (H r) = ∫ t in Ioo l T,
      d (drugConcentration m (u + r • v : Supply T) t) := by
    apply profileIntegral_eval hT hl
    intro t
    exact congrArg d (congrArg (fun f : Profile T => f t) (supplyProfile_affine hm hT u v r)).symm
  have hD := profileIntegral_eval hT hl D (f := fun t => d' (drugConcentration m u t) *
      drugConcentration m v t) (fun _ => rfl)
  have he := (profileIntegral hT l).hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun r => profileIntegral hT l (H r)) (profileIntegral hT l D) 0 at he
  simpa only [hr, hD] using he

private theorem floor_integral {T t₀ : ℝ} (ht₀ : 0 < t₀) (f : ℝ → ℝ) :
    (∫ t in Ioo 0 T, if t₀ ≤ t then f t else 0) = ∫ t in Ioo t₀ T, f t := by
  have hi (t : ℝ) : (if t₀ ≤ t then f t else 0) =
      (Ici t₀).indicator f t := by by_cases h : t₀ ≤ t <;> simp [h]
  simp_rw [hi]
  rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  apply setIntegral_congr_set
  filter_upwards [volume.ae_ne t₀] with t ht
  change (t₀ ≤ t ∧ 0 < t ∧ t < T) ↔ (t₀ < t ∧ t < T)
  exact ⟨fun h => ⟨lt_of_le_of_ne h.1 ht.symm, h.2.2⟩, fun h => ⟨h.1.le, ht₀.trans h.1, h.2⟩⟩

private theorem window_cost_deriv {n : ℕ} {P : Problem n} (hP : P.Hypotheses) (u v : Supply P.T) :
    let s := drugConcentration P.M₀ u
    let b := drugConcentration P.M₀ v
    HasDerivAt (fun r : ℝ => windowPenalty P.sPlus P.sMinus P.t₀ P.T
      (drugConcentration P.M₀ (u + r • v : Supply P.T)))
      (∫ t in Ioo 0 P.T, penaltyGradient P.sPlus P.sMinus P.t₀ (s t) t * b t) 0 := by
  intro s b
  let c := fun (x : ℝ) => 2 * max (x - P.sPlus) 0
  let f := fun (x : ℝ) => -(2 * max (P.sMinus - x) 0)
  have hc : Continuous c := by
    dsimp [c]
    fun_prop
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have h1 := supply_cost_deriv hP.T_pos.le hP.M₀_pos.le (le_refl 0) u v
      (hasDerivAt_ceilingPenalty P.sPlus) hc
  have h2 := supply_cost_deriv hP.T_pos.le hP.M₀_pos.le hP.t₀_pos.le u v
      (hasDerivAt_floorPenalty P.sMinus) hf
  have hs : ContinuousOn s (Icc 0 P.T) := continuous_supplyConcentration hP.T_pos.le u
  have hb : ContinuousOn b (Icc 0 P.T) := continuous_supplyConcentration hP.T_pos.le v
  have hi {F : ℝ → ℝ} (hF : Continuous F) : IntegrableOn (fun t => F (s t) * b t) (Ioo 0 P.T) :=
    (((hF.comp_continuousOn hs).mul hb).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  apply (h1.add h2).congr_deriv
  change (∫ t in Ioo 0 P.T, c (s t) * b t) + (∫ t in Ioo P.t₀ P.T, f (s t) * b t) = _
  rw [← floor_integral hP.t₀_pos (fun t => f (s t) * b t)]
  have hc' : IntegrableOn (fun t => if P.t₀ ≤ t then f (s t) * b t else 0) (Ioo 0 P.T) := by
    apply (Integrable.indicator (hi hf) (measurableSet_Ici (a := P.t₀))).congr
    exact ae_of_all _ fun t => by by_cases h : P.t₀ ≤ t <;> simp [h]
  rw [← integral_add (hi hc) hc']
  apply integral_congr_ae
  exact ae_of_all _ fun t => by by_cases h : P.t₀ ≤ t <;> simp [penaltyGradient, c, f, h, add_mul]

-- Stationarity of the penalized objective.

private theorem conc_pack {m T : ℝ} (hm : 0 ≤ m) {u : ℝ → ℝ} (hu : MemLp u 2
    (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : t ∈ Icc 0 T) : drugConcentration m (hu.toLp u) t = drugConcentration m u t := by
  have hh := concentrationEval_eq hm ht (Lp.memLp (hu.toLp u))
  rw [Lp.toLp_coeFn] at hh
  exact hh.symm.trans (concentrationEval_eq hm ht hu)

private noncomputable def reducedCost {n : ℕ} (P : Problem n) (ε : ℝ) (z : EnergyL2 P.Ω P.T)
    (u : Supply P.T) : ℝ :=
  1 / 2 * ‖z.fst‖ ^ 2 + P.controlCost / 2 * ‖u‖ ^ 2 + ε⁻¹ *
    windowPenalty P.sPlus P.sMinus P.t₀ P.T (drugConcentration P.M₀ u)

private theorem reducedCost_eq {n : ℕ} (P : Problem n) (ε : ℝ) (z : EnergyL2 P.Ω P.T)
    (u : Supply P.T) :
    reducedCost P ε z u = P.penalizedCost ε (fun t x => z.fst (t, x)) u := by
  simp only [reducedCost, Problem.penalizedCost, Problem.cost, ← integral_sq_eq_norm_sq]

private theorem reduced_min {n : ℕ} {P : Problem n} (hP : P.Hypotheses) {ε : ℝ}
    {y : ℝ → Space n → ℝ}
    {g : ℝ → Space n → Space n} {u : ℝ → ℝ} (h : P.IsPenaltyOptimal ε y g u)
    {z : EnergyL2 P.Ω P.T} {v : Supply P.T} (hv : stateEq hP.toHypotheses v z) :
    reducedCost P ε (packEnergy h.1.2.1) (h.1.1.toLp u) ≤ reducedCost P ε z v := by
  have hmin := h.2 _ _ _ (Lp.memLp v) (unpack_state hP.toHypotheses hv)
  rw [reducedCost_eq, reducedCost_eq]
  apply le_trans (le_of_eq ?_) hmin
  unfold Problem.penalizedCost
  congr 1
  · exact cost_congr P h.1.2.1.1.coeFn_toLp h.1.1.coeFn_toLp
  · congr 1
    unfold windowPenalty
    congr 1
    · apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      exact congrArg _ (conc_pack hP.M₀_pos.le h.1.1 (Ioo_subset_Icc_self ht))
    · apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      exact congrArg _ (conc_pack hP.M₀_pos.le h.1.1 ⟨hP.t₀_pos.le.trans ht.1.le, ht.2.le⟩)

private theorem stationary_inner {n : ℕ} {P : Problem n} (hP : P.Hypotheses) (hd : ContDiff ℝ 1 P.d)
    {ε : ℝ} (hε : 0 < ε) {y : ℝ → Space n → ℝ} {g : ℝ → Space n → Space n}
    {u : ℝ → ℝ} (h : P.IsPenaltyOptimal ε y g u)
    (p : EnergyL2 P.Ω P.T) (hm : ∀ f z, Forced hP.toHypotheses (h.1.1.toLp u) f z →
      ⟪p, f⟫_ℝ = -⟪h.1.2.1.1.toLp _, z.fst⟫_ℝ) (v : Supply P.T) :
    let U := h.1.1.toLp u
    let Y := h.1.2.1.1.toLp _
    let a := supplyProfile (m := P.M₀) hP.T_pos.le U
    let b := supplyProfile (m := P.M₀) hP.T_pos.le v
    let c' : Profile P.T := ⟨fun t => deriv P.d (a t) * b t,
        (hd.continuous_deriv_one.comp a.continuous).mul b.continuous⟩
    P.controlCost * ⟪U, v⟫_ℝ = ⟪p.fst, coeffMul hP.toHypotheses c' Y⟫_ℝ -
      ε⁻¹ * ∫ t in Ioo 0 P.T, penaltyGradient P.sPlus P.sMinus P.t₀ (drugConcentration P.M₀ U t) t *
        drugConcentration P.M₀ v t := by
  intro U Y a b c'
  let Z := packEnergy h.1.2.1
  obtain ⟨S, hS⟩ := exists_response hP.toHypotheses U
  let uu := fun r : ℝ => U + r • v
  choose w hw using fun r => exists_packed_state hP.toHypotheses (uu r)
  let z := fun r : ℝ => if r = 0 then Z else w r
  have h₀ : z 0 = Z := by simp [z]
  have hz (r : ℝ) : stateEq hP.toHypotheses (uu r) (z r) := by
    by_cases hr : r = 0
    · subst r
      simpa [uu, h₀, Z, U] using from_raw_state hP.toHypotheses h.1.1 h.1.2
    · simpa [z, hr] using hw r
  let f := scalarLoad P.Ω P.T (coeffMul hP.toHypotheses c' Y)
  have hZ : (z 0).fst = Y := by
    rw [h₀]
    rfl
  have hder : HasDerivAt (fun r => (z r).fst) (S f).fst 0 := by
    simpa only [hZ] using state_curve_deriv hP.toHypotheses hd hz hS
  have hU : HasDerivAt uu v 0 := by
    simpa [uu] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add U
  have hwin := window_cost_deriv hP U v
  have he := ((hder.norm_sq.const_mul (1 / 2)).add (hU.norm_sq.const_mul (P.controlCost / 2))).add
      (hwin.const_mul ε⁻¹)
  have hmin : IsLocalMin (fun r => reducedCost P ε (z r) (uu r)) 0 := by
    apply Eventually.of_forall
    intro r
    simpa only [h₀, uu, zero_smul, add_zero] using reduced_min hP h (hz r)
  -- The rescaled objective has the same minimum and no singular penalty weight.
  have hscaled : IsLocalMin (fun r => ε * reducedCost P ε (z r) (uu r)) 0 :=
    hmin.mono fun _ hr => mul_le_mul_of_nonneg_left hr hε.le
  have hstat := (mul_eq_zero.mp (hscaled.hasDerivAt_eq_zero (he.const_mul ε))).resolve_left hε.ne'
  have hp := hm f (S f) (hS f)
  rw [show ⟪p, f⟫_ℝ = ⟪p.fst, coeffMul hP.toHypotheses c' Y⟫_ℝ from (real_inner_comm ..).trans
    ((load_inner ..).trans (real_inner_comm ..))] at hp
  change 1 / 2 * (2 * ⟪(z 0).fst, (S f).fst⟫_ℝ) + P.controlCost / 2 *
    (2 * ⟪uu 0, v⟫_ℝ) + ε⁻¹ * _ = 0 at hstat
  rw [hZ, show uu 0 = U by simp [uu]] at hstat
  change _ = -⟪Y, (S f).fst⟫_ℝ at hp
  linarith only [hp, hstat]

private theorem pair_profile_integral {n : ℕ} {P : Problem n} (hP : P.Hypotheses)
    {y : ℝ → Space n → ℝ} (hy : MemLp (Function.uncurry y) 2 (volume.restrict (cylinder P.Ω P.T)))
    (p : EnergyL2 P.Ω P.T) (c : Profile P.T) {a b : ℝ → ℝ} (hc : ∀ t : Icc 0 P.T, c t = a t * b t) :
    let F (t : ℝ) := a t * (∫ x in P.Ω, y t x * p.fst (t, x)) * b t
    IntegrableOn F (Ioo 0 P.T) ∧ ⟪p.fst, coeffMul hP.toHypotheses c (hy.toLp _)⟫_ℝ =
      ∫ t in Ioo 0 P.T, F t := by
  intro F
  let μ := (volume : Measure ℝ).restrict (Ioo 0 P.T)
  let ν := (volume : Measure (Space n)).restrict P.Ω
  have hμ : volume.restrict (cylinder P.Ω P.T) = μ.prod ν := by
    dsimp [μ, ν]
    rw [Measure.prod_restrict]
    rfl
  let w := coeffMul hP.toHypotheses c (hy.toLp _)
  let H (q : TimeSpace n) := ⟪p.fst q, w q⟫_ℝ
  have hH : Integrable H (μ.prod ν) := hμ ▸ L2.integrable_inner (𝕜 := ℝ) p.fst w
  have he : H =ᵐ[μ.prod ν] fun q => (a q.1 * b q.1) * (y q.1 q.2 * p.fst q) := by
    rw [← hμ]
    filter_upwards [ae_cylinder hP.isOpen_Ω P.T, coeffMul_ae hP.toHypotheses c (hy.toLp _),
      hy.coeFn_toLp] with q hq hw hh
    change (hy.toLp _) q = y q.1 q.2 at hh
    simp only [H, Real.inner_apply, w, hw, hh, projIcc_of_mem _ (Ioo_subset_Icc_self hq.1), hc]
    ring
  have hF : (fun t => ∫ x, H (t, x) ∂ν) =ᵐ[μ] F := by
    filter_upwards [Measure.ae_ae_of_ae_prod he] with t ht
    change (∫ x, H (t, x) ∂ν) = a t * (∫ x, y t x * p.fst (t, x) ∂ν) * b t
    rw [integral_congr_ae ht, integral_const_mul]
    ring
  exact ⟨hH.integral_prod_left.congr hF,
    (hμ ▸ (integral_prod H hH) : (∫ q in cylinder P.Ω P.T, H q) = _).trans (integral_congr_ae hF)⟩

private theorem stationary_control {n : ℕ} {P : Problem n} (hP : P.Hypotheses)
    (hd : ContDiff ℝ 1 P.d)
    {ε : ℝ} (hε : 0 < ε) {y : ℝ → Space n → ℝ} {g : ℝ → Space n → Space n}
    {u : ℝ → ℝ} (h : P.IsPenaltyOptimal ε y g u)
    {p : EnergyL2 P.Ω P.T} (hm : ∀ f z, Forced hP.toHypotheses (h.1.1.toLp u) f z →
      ⟪p, f⟫_ℝ = -⟪h.1.2.1.1.toLp _, z.fst⟫_ℝ) {p₂ : ℝ → ℝ}
    (hz : P.IsAdjointState ε y u (fun t x => p.fst (t, x)) (fun t x => p.snd (t, x)) p₂) :
    u =ᵐ[volume.restrict (Ioo 0 P.T)] fun t => p₂ t / P.controlCost := by
  let U := h.1.1.toLp u
  let Y := h.1.2.1.1.toLp _
  let s := drugConcentration P.M₀ u
  let src := sourceTerm P ε y u (fun t x => p.fst (t, x))
  have hsrc : IntervalIntegrable src volume 0 P.T :=
    intervalIntegrable_sourceTerm hP.T_pos.le hd h.1.1 h.1.2.1.1 hz.1.1.1
  apply control_of_firstVariation hP.T_pos.le hP.controlCost_pos.ne' hsrc
    ((adjoint_iff_terminalEq ..).mp hz).2 h.1.1
  intro v hv
  let V := hv.toLp v
  let b := drugConcentration P.M₀ v
  let c : Profile P.T := ⟨fun t => deriv P.d (s t) * b t, by
    have hS : ContinuousOn s (Icc 0 P.T) := (continuous_supplyConcentration hP.T_pos.le U).congr
      (fun _ ht => (conc_pack hP.M₀_pos.le h.1.1 ht).symm)
    have hB : ContinuousOn b (Icc 0 P.T) := (continuous_supplyConcentration hP.T_pos.le V).congr
      (fun _ ht => (conc_pack hP.M₀_pos.le hv ht).symm)
    exact continuousOn_iff_continuous_domRestrict.mp
      ((hd.continuous_deriv_one.comp_continuousOn hS).mul hB)⟩
  let pen := fun t => penaltyGradient P.sPlus P.sMinus P.t₀ (s t) t
  let F := fun t => deriv P.d (s t) * (∫ x in P.Ω, y t x * p.fst (t, x)) * b t
  have he := stationary_inner hP hd hε h p hm V
  dsimp only at he
  have hc : (⟨fun t => deriv P.d (supplyProfile (m := P.M₀) hP.T_pos.le U t) *
      supplyProfile (m := P.M₀) hP.T_pos.le V t, by
        fun_prop (disch := exact hd.continuous_deriv_one)⟩ : Profile P.T) = c := by
    ext t
    change deriv P.d (drugConcentration P.M₀ U t) * drugConcentration P.M₀ V t = _
    rw [conc_pack hP.M₀_pos.le h.1.1 t.property, conc_pack hP.M₀_pos.le hv t.property]
    rfl
  rw [hc] at he
  have hUV : ⟪U, V⟫_ℝ = ∫ t in Ioo 0 P.T, u t * v t := by
    rw [pairing_eq_integral h.1.1.coeFn_toLp hv.coeFn_toLp]
    exact integral_congr_ae (ae_of_all _ (fun _ => mul_comm ..))
  have hpen : (∫ t in Ioo 0 P.T, penaltyGradient P.sPlus P.sMinus P.t₀
      (drugConcentration P.M₀ U t) t * drugConcentration P.M₀ V t) =
      ∫ t in Ioo 0 P.T, pen t * b t := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only
    rw [conc_pack hP.M₀_pos.le h.1.1 (Ioo_subset_Icc_self ht), conc_pack hP.M₀_pos.le hv
      (Ioo_subset_Icc_self ht)]
  obtain ⟨hFi, hpair⟩ := pair_profile_integral hP h.1.2.1.1 p c (a := fun t =>
    deriv P.d (s t)) (b := b) (fun _ => rfl)
  rw [hUV, hpair, hpen] at he
  simp only [intervalIntegral.integral_of_le hP.T_pos.le, integral_Ioc_eq_integral_Ioo]
  apply he.trans
  change (∫ t in Ioo 0 P.T, F t) - ε⁻¹ * (∫ t in Ioo 0 P.T, pen t * b t) = ∫ t in Ioo 0 P.T,
    src t * b t
  have hbcont : ContinuousOn b (uIcc 0 P.T) := by
    rw [uIcc_of_le hP.T_pos.le]
    exact (continuous_supplyConcentration hP.T_pos.le V).congr
      (fun _ ht => (conc_pack hP.M₀_pos.le hv ht).symm)
  have hi := ((intervalIntegrable_iff_integrableOn_Icc_of_le hP.T_pos.le).mp
      (hsrc.mul_continuousOn hbcont)).mono_set Ioo_subset_Icc_self
  have ht (t : ℝ) : ε⁻¹ * (pen t * b t) = F t - src t * b t := by
    dsimp [F, src, pen, sourceTerm, s]
    ring
  rw [← integral_const_mul]
  simp_rw [ht]
  rw [integral_sub hFi hi]
  ring

/-- **Optimality system of the penalized tumor-control problem.** Let the problem `P` satisfy
(i)–(ii) with `λ > 0`, `s₋ > 0` and `t₀ > 0` (`Problem.Hypotheses`), and let the growth rate `d` be
continuously differentiable, as the derivative `d'` in equation (10) requires. Let `ε > 0` and let
`(y, g, u)` solve the penalized Problem (P_ε) (`Problem.IsPenaltyOptimal`), with concentration
`s = drugConcentration M₀ u`. Then there is an adjoint state `(p₁, h₁, p₂)`
(`Problem.IsAdjointState`) solving the dual system
`-p₁' + A p₁ - d(s) p₁ = -y`, `p₁(T) = 0`, and
`-p₂' + M₀ p₂ + ε⁻¹ f₁'(s) + ε⁻¹ χ(s, t) = d'(s) (y, p₁)`, `p₂(T) = 0`,
where `A = -∇ · (k ∇ ·)` with Dirichlet conditions, `f₁'(s) = 2 (s - s₊)₊`,
`χ(s, t) = -2 (s₋ - s)₊` for `t ≥ t₀` and `0` for `t < t₀`, and `(y, p₁)(t) = ∫_Ω y p₁ dx`; the
optimal supply is `u = λ⁻¹ p₂` almost everywhere on `(0, T)`; and the adjoint state is unique:
every adjoint state agrees with `(p₁, h₁)` almost everywhere on `Q` and with `p₂` on `[0, T]`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 4, equations (9) and (10),
https://doi.org/10.48550/arXiv.2407.08345. -/
public theorem exists_isAdjointState {n : ℕ} (P : Problem n) (hP : P.Hypotheses)
    (hd : ContDiff ℝ 1 P.d) {ε : ℝ} (hε : 0 < ε) {y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {u : ℝ → ℝ}
    (h : P.IsPenaltyOptimal ε y g u) :
    ∃ p₁ h₁ p₂, P.IsAdjointState ε y u p₁ h₁ p₂ ∧
      u =ᵐ[volume.restrict (Ioo 0 P.T)] (fun t => p₂ t / P.controlCost) ∧
      ∀ q₁ k₁ q₂, P.IsAdjointState ε y u q₁ k₁ q₂ →
        Function.uncurry q₁ =ᵐ[volume.restrict (cylinder P.Ω P.T)] Function.uncurry p₁ ∧
          Function.uncurry k₁ =ᵐ[volume.restrict (cylinder P.Ω P.T)] Function.uncurry h₁ ∧
          EqOn q₂ p₂ (Icc 0 P.T) := by
  obtain ⟨p, hp, hm⟩ := exists_backward_moment hP.toHypotheses h.1.1 h.1.2.1.1
  obtain ⟨p₂, hz, _⟩ := extend_backward hP.T_pos.le hd h.1.1 h.1.2.1.1 hp (ε := ε)
  refine ⟨_, _, p₂, hz, stationary_control hP hd hε h hm hz, fun q k w hw => ?_⟩
  obtain ⟨he, hk⟩ := spatial_pair_unique hP.toHypotheses h.1.1 h.1.2.1.1 hw.1 hp
  exact ⟨he, hk, adjoint_scalar_eqOn hP.T_pos.le hd h.1.1 h.1.2.1.1 hz hw he⟩

end WantedExt.Biology.CancerGenomics.DrugWindowTumorControlWanted
