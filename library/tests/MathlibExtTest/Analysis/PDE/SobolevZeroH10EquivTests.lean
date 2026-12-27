/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.Analysis.PDE.SobolevZeroH10Equiv

/-! # Tests for `memSobolevZeroOn_one_two_iff`

Exercises both directions of `memSobolevZeroOn_one_two_iff`, a nonzero smooth bump function on
a bounded open interval in `ℝ¹`, edge cases (`ℝ⁰` and the empty open set), and negative tests
showing that constant `1` fails membership both on `ℝ¹` (not in `L²`) and on `(-1, 1)`
(`ball 0 1`, nonzero boundary value, even though `1 ∈ H¹(-1, 1)`).
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)
open MathlibExt.Analysis.PDE.ZeroBoundarySobolev
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv)

-- Edge case 1: empty open set in ℝ¹ contains the constant 1.
example : MemSobolevZeroOn 1 2 (⊥ : TopologicalSpace.Opens (E 1)) le_rfl (by norm_num) (by simp)
    (fun _ => (1 : ℝ)) := by
  refine (memSobolevZeroOn_one_two_iff ⊥ (fun _ => 1)).mpr ?_
  have hμ : volume.restrict ((⊥ : TopologicalSpace.Opens (E 1)) : Set (E 1)) = 0 := by simp
  refine ⟨by rw [hμ]; simp [MemLp], fun _ => (0 : E 1 → ℝ),
    fun _ => ⟨by rw [hμ]; simp [MemLp], fun _ _ => by simp⟩,
    fun _ => (0 : E 1 → ℝ), fun _ => ⟨contDiff_const, HasCompactSupport.zero, by simp⟩,
    ?_, fun _ => ?_⟩
  · simp
  · simp

-- Edge case 2: zero-dimensional space ℝ⁰, where constant 1 is a nonzero test function.
example : MemH10On ((⊤ : TopologicalSpace.Opens (E 0)) : Set (E 0)) (fun _ => (1 : ℝ)) := by
  let U : TopologicalSpace.Opens (E 0) := ⊤
  let : Subsingleton (E 0) := ⟨fun x y => by ext i; exact Fin.elim0 i⟩
  have hφ : IsTestFunctionOn (U : Set (E 0)) (fun _ => (1 : ℝ)) :=
    ⟨contDiff_const, (Set.toFinite _).isCompact, Set.subset_univ _⟩
  refine (memSobolevZeroOn_one_two_iff U (fun _ => 1)).mp ?_
  have hLp : MemLp (fun _ : E 0 => (1 : ℝ)) 2 (volume.restrict (U : Set (E 0))) :=
    hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hloc := locallyIntegrableOn_of_locallyIntegrable_restrict (hLp.locallyIntegrable one_le_two)
  refine ⟨⟨hLp, ?_⟩, fun ε hε => ⟨fun _ => 1, hφ, ?_⟩⟩
  · change sobolevNorm 1 2 (U : Set (E 0)) (fun _ => 1) < ⊤
    have hidx : multiIndices 0 1 = {0} := by
      ext m
      have hm : m = 0 := funext fun i => Fin.elim0 i
      subst m
      simp [multiIndices]
      exact Subsingleton.elim _ _
    rw [sobolevNorm, hidx, Finset.sum_singleton]
    exact (iInf₂_le (fun _ : E 0 => (1 : ℝ))
      ⟨hLp.aestronglyMeasurable, isWeakDerivOn_zero_self hloc⟩).trans_lt hLp.eLpNorm_lt_top
  · change sobolevNorm 1 2 (U : Set (E 0)) ((fun _ => 1) - (fun _ => 1)) < ε
    simpa only [sub_self, sobolevNorm_zero] using hε

-- Positive test: a nonzero bump function on `ball 0 2 ⊂ ℝ¹` lies in `W^{1,2}_0` and `H¹₀`.
example : ∃ u : E 1 → ℝ, u 0 = 1 ∧
    MemSobolevZeroOn 1 2 ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
      le_rfl (by norm_num) (by simp) u ∧
    MemH10On (Metric.ball (0 : E 1) 2) u := by
  let U : TopologicalSpace.Opens (E 1) := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
  let b : ContDiffBump (0 : E 1) := ⟨1, 3 / 2, zero_lt_one, by norm_num⟩
  have hts : tsupport (b : E 1 → ℝ) ⊆ (U : Set (E 1)) := by
    rw [b.tsupport_eq]
    exact Metric.closedBall_subset_ball (by norm_num)
  have htest : IsTestFunctionOn (U : Set (E 1)) (b : E 1 → ℝ) :=
    ⟨b.contDiff, b.hasCompactSupport, hts⟩
  have hLp : MemLp (b : E 1 → ℝ) 2 (volume.restrict (U : Set (E 1))) :=
    htest.1.continuous.memLp_of_hasCompactSupport htest.2.1
  have hH10 : MemH10On (U : Set (E 1)) (b : E 1 → ℝ) := by
    refine ⟨hLp, fun i => partialDeriv i (b : E 1 → ℝ), fun i => ?_,
      fun _ => b, fun _ => htest, by simp, fun i => by simp⟩
    have hsub : tsupport (partialDeriv i (b : E 1 → ℝ)) ⊆ tsupport (b : E 1 → ℝ) := by
      refine (closure_mono (t := Function.support (fderiv ℝ (b : E 1 → ℝ))) ?_).trans
        (tsupport_fderiv_subset ℝ)
      intro x hx
      by_contra hx'
      exact hx (by simp [partialDeriv, Function.notMem_support.mp hx'])
    have hb' : IsTestFunctionOn (U : Set (E 1)) (partialDeriv i (b : E 1 → ℝ)) :=
      ⟨(htest.1.fderiv_right (by simp)).clm_apply contDiff_const,
        b.hasCompactSupport.of_isClosed_subset isClosed_closure hsub, hsub.trans hts⟩
    refine ⟨hb'.1.continuous.memLp_of_hasCompactSupport hb'.2.1, fun ψ hψ => ?_⟩
    have hψsub : tsupport (partialDeriv i ψ) ⊆ tsupport ψ := by
      refine (closure_mono (t := Function.support (fderiv ℝ ψ)) ?_).trans
        (tsupport_fderiv_subset ℝ)
      intro x hx
      by_contra hx'
      exact hx (by simp [partialDeriv, Function.notMem_support.mp hx'])
    have hψ' : IsTestFunctionOn (U : Set (E 1)) (partialDeriv i ψ) :=
      ⟨(hψ.1.fderiv_right (by simp)).clm_apply contDiff_const,
        hψ.2.1.of_isClosed_subset isClosed_closure hψsub, hψsub.trans hψ.2.2⟩
    have h₁ : (∫ x in (U : Set (E 1)), b x * partialDeriv i ψ x) =
        ∫ x, b x * partialDeriv i ψ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (htest.2.2 h)), zero_mul]
    have h₂ : (∫ x in (U : Set (E 1)), partialDeriv i (b : E 1 → ℝ) x * ψ x) =
        ∫ x, partialDeriv i (b : E 1 → ℝ) x * ψ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hb'.2.2 h)), zero_mul]
    rw [h₁, h₂]
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure (E 1)))
      ((hb'.1.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
      ((b.continuous.mul hψ'.1.continuous).integrable_of_hasCompactSupport
        b.hasCompactSupport.mul_right)
      ((b.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport
        b.hasCompactSupport.mul_right)
      (fun x _ => (htest.1.differentiable (by simp)) x)
      (fun x _ => (hψ.1.differentiable (by simp)) x)
  refine ⟨b, b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one),
    (memSobolevZeroOn_one_two_iff U b).mpr hH10, hH10⟩

-- Negative test 1: constant 1 is not in W^{1,2}_0(ℝ¹) because it is not in L²(ℝ¹).
example : ¬ MemSobolevZeroOn 1 2 (⊤ : TopologicalSpace.Opens (E 1))
    le_rfl (by norm_num) (by simp) (fun _ => (1 : ℝ)) := by
  intro h
  have hLp : MemLp (fun _ : E 1 => (1 : ℝ)) 2 volume := by
    have := ((memSobolevZeroOn_one_two_iff ⊤ (fun _ => 1)).mp h).1
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using this
  have hfin : volume (Set.univ : Set (E 1)) < ⊤ := by
    have := hLp.eLpNorm_lt_top
    have hvol_ne : (volume : Measure (E 1)) ≠ 0 := by
      intro h0
      have hpos := Metric.measure_ball_pos (volume : Measure (E 1)) 0 zero_lt_one
      simp [h0] at hpos
    rw [eLpNorm_const (1 : ℝ) (by norm_num) hvol_ne] at this
    simp at this
  simp at hfin

-- Negative test 2: constant 1 on `ball 0 1 ⊂ ℝ¹` is in `H¹` yet not in `W^{1,2}_0`.
example : ¬ MemSobolevZeroOn 1 2 (⟨Metric.ball (0 : E 1) 1, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (E 1))
    le_rfl (by norm_num) (by simp) (fun _ => (1 : ℝ)) := by
  intro h
  let U : TopologicalSpace.Opens (E 1) := ⟨Metric.ball (0 : E 1) 1, Metric.isOpen_ball⟩
  have hH10 := (memSobolevZeroOn_one_two_iff U (fun _ => 1)).mp h
  obtain ⟨-, Du, hDu, φ, hφ, hφ_tend, hDφ_tend⟩ := hH10
  let i0 : Fin 1 := 0
  let μ := volume.restrict (U : Set (E 1))
  have hfin : volume (U : Set (E 1)) < ⊤ := Metric.isBounded_ball.measure_lt_top
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hfin⟩
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have hpos := Metric.measure_ball_pos (volume : Measure (E 1)) 0 zero_lt_one
    have hU0 : volume (U : Set (E 1)) = 0 := by
      have := congrArg (fun m => m Set.univ) h0
      simpa [μ] using this
    exact hpos.ne' hU0
  -- First, Du i0 = 0 a.e. on U because constant 1 has zero weak partial derivative.
  have hzero_wd : IsWeakPartialDerivOn (U : Set (E 1)) i0 (fun _ => (1 : ℝ)) 0 := by
    intro ψ hψ
    simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero]
    have hψsub : tsupport (partialDeriv i0 ψ) ⊆ tsupport ψ := by
      refine (closure_mono (t := Function.support (fderiv ℝ ψ)) ?_).trans
        (tsupport_fderiv_subset ℝ)
      intro x hx
      by_contra hx'
      exact hx (by simp [partialDeriv, Function.notMem_support.mp hx'])
    have hψ' : IsTestFunctionOn (U : Set (E 1)) (partialDeriv i0 ψ) :=
      ⟨(hψ.1.fderiv_right (by simp)).clm_apply contDiff_const,
        hψ.2.1.of_isClosed_subset isClosed_closure hψsub, hψsub.trans hψ.2.2⟩
    have hfull : (∫ x in (U : Set (E 1)), (1 : ℝ) * partialDeriv i0 ψ x) =
        ∫ x, (1 : ℝ) * partialDeriv i0 ψ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hψ'.2.2 hm)), mul_zero]
    rw [hfull]
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure (E 1)))
      (f := fun _ : E 1 => (1 : ℝ)) (g := ψ) (v := EuclideanSpace.single i0 1)
      (by simp)
      ((hψ'.1.continuous.const_mul 1).integrable_of_hasCompactSupport
        (by simpa using hψ'.2.1))
      ((hψ.1.continuous.const_mul 1).integrable_of_hasCompactSupport
        (by simpa using hψ.2.1))
      (fun _ _ => differentiableAt_const 1)
      (fun x _ => (hψ.1.differentiable (by simp)) x)
    simpa [partialDeriv] using hibp
  have hDu_zero : Du i0 =ᵐ[μ] 0 := by
    apply (ae_restrict_iff' U.isOpen.measurableSet).2
    have hloc := locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hDu i0).1.locallyIntegrable one_le_two)
    have hUopen : IsOpen (U : Set (E 1)) := U.isOpen
    exact hUopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun ψ hψ hψc hψU => by
      have ht : IsTestFunctionOn (U : Set (E 1)) ψ := ⟨hψ, hψc, hψU⟩
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set (E 1))) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hψU hm)), zero_smul])]
      simp only [smul_eq_mul, mul_comm (ψ _)]
      have h1 := (hDu i0).2 ψ ht
      have h2 := hzero_wd ψ ht
      simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero] at h2
      linarith
  -- Thus ∂₀(φ k) → 0 in L²(U) and φ k → 1 in L²(U).
  have hDφ_zero : Tendsto (fun k => eLpNorm (partialDeriv i0 (φ k)) 2 μ) atTop (𝓝 0) := by
    refine (hDφ_tend i0).congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [hDu_zero] with x hx
    simp [hx]
  -- Test against the coordinate function `coord x = x 0`:
  -- `∫_U x₀ ∂₀(φ k) = -∫_U φ k`, whose LHS → 0 while RHS → -|U| < 0.
  let coord : E 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) i0
  have hcoord_Lp : MemLp coord 2 μ := by
    refine MemLp.of_bound coord.continuous.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    exact (PiLp.norm_apply_le x i0).trans (le_of_lt (by simpa [U] using hx))
  have hIBP (k : ℕ) :
      ∫ x in (U : Set (E 1)), coord x * partialDeriv i0 (φ k) x =
        -∫ x in (U : Set (E 1)), φ k x := by
    have hk := hφ k
    have hφ'sub : tsupport (partialDeriv i0 (φ k)) ⊆ tsupport (φ k) := by
      refine (closure_mono (t := Function.support (fderiv ℝ (φ k))) ?_).trans
        (tsupport_fderiv_subset ℝ)
      intro x hx
      by_contra hx'
      exact hx (by simp [partialDeriv, Function.notMem_support.mp hx'])
    have hφ' : IsTestFunctionOn (U : Set (E 1)) (partialDeriv i0 (φ k)) :=
      ⟨(hk.1.fderiv_right (by simp)).clm_apply contDiff_const,
        hk.2.1.of_isClosed_subset isClosed_closure hφ'sub, hφ'sub.trans hk.2.2⟩
    have h1 : (∫ x in (U : Set (E 1)), coord x * partialDeriv i0 (φ k) x) =
        ∫ x, coord x * partialDeriv i0 (φ k) x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hφ'.2.2 hm)), mul_zero]
    have h2 : (∫ x in (U : Set (E 1)), φ k x) = ∫ x, φ k x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun hm => hx (hk.2.2 hm))
    rw [h1, h2]
    have hcoord_d : ∀ x : E 1,
        fderiv ℝ (fun y : E 1 => coord y) x (EuclideanSpace.single i0 1) = 1 := by
      intro x
      rw [coord.fderiv]
      simp [coord, EuclideanSpace.single]
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure (E 1))) (f := coord) (g := φ k) (v := EuclideanSpace.single i0 1)
      (by
        simpa only [hcoord_d, one_mul] using
          hk.1.continuous.integrable_of_hasCompactSupport hk.2.1)
      ((coord.continuous.mul hφ'.1.continuous).integrable_of_hasCompactSupport
        hφ'.2.1.mul_left)
      ((coord.continuous.mul hk.1.continuous).integrable_of_hasCompactSupport
        hk.2.1.mul_left)
      (fun _ _ => coord.differentiableAt)
      (fun x _ => (hk.1.differentiable (by simp)) x)
    simpa only [hcoord_d, one_mul, partialDeriv] using hibp
  have h1_Lp : MemLp (fun _ : E 1 => (1 : ℝ)) 2 μ := by
    refine MemLp.of_bound aestronglyMeasurable_const 1 ?_
    filter_upwards with x; simp
  have hL1_bound (f : E 1 → ℝ) (hf : MemLp f 2 μ) :
      |∫ x in (U : Set (E 1)), f x| ≤
        (eLpNorm (fun _ : E 1 => (1 : ℝ)) 2 μ * eLpNorm f 2 μ).toReal := by
    calc |∫ x in (U : Set (E 1)), f x|
        ≤ ∫ x in (U : Set (E 1)), ‖f x‖ := abs_integral_le_integral_abs
      _ = (∫⁻ x in (U : Set (E 1)), ‖f x‖ₑ).toReal := by
          rw [← ofReal_integral_norm_eq_lintegral_eNorm (hf.integrable one_le_two),
            ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
      _ = (eLpNorm f 1 μ).toReal := by
          congr 1; exact (eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable).symm
      _ ≤ (eLpNorm f 2 μ * μ Set.univ ^ (1 / (1 : ℝ) - 1 / 2)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simpa [μ] using hfin.ne)))
            (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hf.aestronglyMeasurable)
      _ = (eLpNorm (fun _ : E 1 => (1 : ℝ)) 2 μ * eLpNorm f 2 μ).toReal := by
          rw [eLpNorm_const (1 : ℝ) (by norm_num) hμ_ne, mul_comm]
          congr 2; simp; norm_num
  have hLHS_tend : Tendsto (fun k => ∫ x in (U : Set (E 1)), coord x * partialDeriv i0 (φ k) x)
      atTop (𝓝 0) := by
    have hbound (k : ℕ) :
        |∫ x in (U : Set (E 1)), coord x * partialDeriv i0 (φ k) x| ≤
          (eLpNorm coord 2 μ * eLpNorm (partialDeriv i0 (φ k)) 2 μ).toReal := by
      have hk := hφ k
      have hφ'sub : tsupport (partialDeriv i0 (φ k)) ⊆ tsupport (φ k) := by
        refine (closure_mono (t := Function.support (fderiv ℝ (φ k))) ?_).trans
          (tsupport_fderiv_subset ℝ)
        intro x hx
        by_contra hx'
        exact hx (by simp [partialDeriv, Function.notMem_support.mp hx'])
      have hφ'Lp : MemLp (partialDeriv i0 (φ k)) 2 μ :=
        ((hk.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
          contDiff_const).continuous.memLp_of_hasCompactSupport
          (hk.2.1.of_isClosed_subset isClosed_closure hφ'sub)
      calc |∫ x in (U : Set (E 1)), coord x * partialDeriv i0 (φ k) x|
          ≤ ∫ x in (U : Set (E 1)), ‖coord x * partialDeriv i0 (φ k) x‖ :=
            abs_integral_le_integral_abs
        _ ≤ (eLpNorm coord 2 μ * eLpNorm (partialDeriv i0 (φ k)) 2 μ).toReal := by
            rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _),
              show (∫ x in (U : Set (E 1)), ‖coord x * partialDeriv i0 (φ k) x‖) =
                ∫ x, ‖(⇑coord * partialDeriv i0 (φ k)) x‖ ∂μ from rfl,
              ofReal_integral_norm_eq_lintegral_eNorm (hcoord_Lp.integrable_mul hφ'Lp)]
            refine ENNReal.toReal_mono
              (ENNReal.mul_ne_top hcoord_Lp.eLpNorm_lt_top.ne hφ'Lp.eLpNorm_lt_top.ne) ?_
            have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
              hcoord_Lp.aestronglyMeasurable.eNorm hφ'Lp.aestronglyMeasurable.eNorm
            rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hcoord_Lp.aestronglyMeasurable,
              eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hφ'Lp.aestronglyMeasurable]
            simpa only [Pi.mul_apply, eNorm_mul, eLpNorm', ENNReal.toReal_ofNat] using hholder
    refine squeeze_zero_norm hbound ?_
    have hmul : Tendsto (fun k => eLpNorm coord 2 μ * eLpNorm (partialDeriv i0 (φ k)) 2 μ)
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hDφ_zero (Or.inr hcoord_Lp.eLpNorm_lt_top.ne)
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmul
  have hRHS_tend : Tendsto (fun k => ∫ x in (U : Set (E 1)), φ k x)
      atTop (𝓝 (∫ _ in (U : Set (E 1)), (1 : ℝ))) := by
    have hsub_tend : Tendsto (fun k => ∫ x in (U : Set (E 1)), (φ k x - 1)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => hL1_bound (φ k - fun _ => 1) ?_) ?_
      · exact ((hφ k).1.continuous.memLp_of_hasCompactSupport (hφ k).2.1).sub h1_Lp
      · have hmul : Tendsto (fun k => eLpNorm (fun _ : E 1 => (1 : ℝ)) 2 μ *
            eLpNorm (φ k - fun _ => 1) 2 μ) atTop (𝓝 0) := by
          simpa using ENNReal.Tendsto.const_mul hφ_tend (Or.inr h1_Lp.eLpNorm_lt_top.ne)
        exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmul
    have h1_int : Integrable (fun _ : E 1 => (1 : ℝ)) μ :=
      integrableOn_const (by simpa using hfin.ne)
    have hadd : Tendsto (fun k => (∫ x in (U : Set (E 1)), (φ k x - 1)) +
        ∫ _ in (U : Set (E 1)), (1 : ℝ)) atTop
        (𝓝 (∫ _ in (U : Set (E 1)), (1 : ℝ))) := by
      simpa only [zero_add] using hsub_tend.add_const (∫ _ in (U : Set (E 1)), (1 : ℝ))
    refine hadd.congr fun k => ?_
    have hφ_int : Integrable (φ k) μ :=
      ((hφ k).1.continuous.integrable_of_hasCompactSupport (hφ k).2.1).restrict
    have hsub := integral_sub hφ_int h1_int
    linarith
  have hvol_eq : ∫ _ in (U : Set (E 1)), (1 : ℝ) = 0 := by
    have heq := tendsto_nhds_unique hLHS_tend (hRHS_tend.neg.congr fun k => (hIBP k).symm)
    linarith
  have hvol_pos : (0 : ℝ) < volume.real (U : Set (E 1)) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' hfin.ne
  rw [setIntegral_const, smul_eq_mul, mul_one] at hvol_eq
  linarith
