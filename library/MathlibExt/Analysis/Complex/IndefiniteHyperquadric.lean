/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AnalyticCyclePairings
public import MathlibExt.Analysis.Complex.ComplexHessian
public import MathlibExt.Analysis.Complex.SeveralVariables.CauchyGreenParam
public import MathlibExt.Geometry.Manifold.SmoothBoundary

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Complex lines on an indefinite hyperquadric in `ℂ³`

The coordinates are ordered as `(z₁, z₂, w)`. For the real defining function
`r(z₁, z₂, w) = ‖z₁‖² - ‖z₂‖² - Im w`, this module proves that:

1. at each point `p ∈ M = {r = 0}`, `r` is a smooth local defining function for `{r < 0}` with
   nonzero manifold differential, and the Levi pairing on `ker ∂r` is Hermitian, nondegenerate,
   and takes both positive and negative diagonal values;
2. every complex line `L θ = {(e^{iθ} s, s, 0) | s ∈ ℂ}` lies in `M`;
3. every analytic subset `X ⊆ ℂ³` containing all `L θ` contains the plane `P = {w = 0}`;
4. `P ⊄ M`, and consequently no analytic subset of `M` contains all `L θ`.

The proof of part 3 uses the one-variable identity theorem on circles around `0` to show `X`
contains a neighborhood of `0` in `P`, and then propagates along complex lines inside convex
balls using the connectedness of `P`.
-/

@[expose] public section

open MathlibExt.AlgebraicGeometry.AnalyticCyclePairings
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MetaMathlibExt
open scoped ComplexConjugate Manifold ContDiff Topology

namespace Complex

private noncomputable def hypR (z : Coordinates 3) : ℝ :=
  ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 - (z 2).im

private noncomputable def projR (j : Fin 3) : Coordinates 3 →L[ℝ] ℂ :=
  (EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ

private noncomputable def hypRDeriv (p : Coordinates 3) : Coordinates 3 →L[ℝ] ℝ :=
  2 • (innerSL ℝ (p 0)).comp (projR 0) -
  2 • (innerSL ℝ (p 1)).comp (projR 1) -
  Complex.imCLM.comp (projR 2)

private lemma hypRDeriv_apply (p v : Coordinates 3) :
    hypRDeriv p v =
      2 * ((p 0).re * (v 0).re + (p 0).im * (v 0).im) -
      2 * ((p 1).re * (v 1).re + (p 1).im * (v 1).im) -
      (v 2).im := by
  simp only [hypRDeriv, projR, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', PiLp.proj_apply,
    innerSL_apply_apply, Complex.imCLM_apply, Complex.inner]
  simp only [Complex.mul_re, conj_re, conj_im]
  ring

private lemma hasFDerivAt_hypR (p : Coordinates 3) :
    HasFDerivAt hypR (hypRDeriv p) p := by
  have hnorm_sq : ∀ j : Fin 3,
      HasFDerivAt (fun z : Coordinates 3 => ‖z j‖ ^ 2)
        (2 • (innerSL ℝ (p j)).comp (projR j)) p := fun j =>
    ((projR j).hasFDerivAt (x := p)).norm_sq
  have him : HasFDerivAt (fun z : Coordinates 3 => (z 2).im)
      (Complex.imCLM.comp (projR 2)) p :=
    Complex.imCLM.hasFDerivAt.comp p (projR 2).hasFDerivAt
  exact ((hnorm_sq 0).sub (hnorm_sq 1)).sub him

private lemma fderiv_hypR (p : Coordinates 3) : fderiv ℝ hypR p = hypRDeriv p :=
  (hasFDerivAt_hypR p).fderiv

private lemma contDiff_hypR : ContDiff ℝ ∞ hypR := by
  have hnsq : ∀ j : Fin 3,
      ContDiff ℝ ∞ (fun z : Coordinates 3 => ‖z j‖ ^ 2) := fun j => by
    have h : (fun z : Coordinates 3 => ‖z j‖ ^ 2) =
        fun z => ((z j).re) ^ 2 + ((z j).im) ^ 2 := by
      ext z
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [h]
    exact ((Complex.reCLM.contDiff.comp (projR j).contDiff).pow 2).add
      ((Complex.imCLM.contDiff.comp (projR j).contDiff).pow 2)
  exact ((hnsq 0).sub (hnsq 1)).sub (Complex.imCLM.contDiff.comp (projR 2).contDiff)

private noncomputable def hypRDerivLin :
    Coordinates 3 →ₗ[ℝ] (Coordinates 3 →L[ℝ] ℝ) where
  toFun a := hypRDeriv a + Complex.imCLM.comp (projR 2)
  map_add' a b := by
    ext v
    simp only [hypRDeriv_apply, add_apply,
      ContinuousLinearMap.comp_apply, Complex.imCLM_apply, projR,
      ContinuousLinearMap.coe_restrictScalars', PiLp.proj_apply,
      PiLp.add_apply, Complex.add_re, Complex.add_im]
    ring
  map_smul' c a := by
    ext v
    simp only [hypRDeriv_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.imCLM_apply, projR, ContinuousLinearMap.coe_restrictScalars',
      PiLp.proj_apply, PiLp.smul_apply, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      smul_eq_mul, RingHom.id_apply]
    ring

private lemma realHessian_hypR (p a b : Coordinates 3) :
    realHessian hypR p a b =
      2 * ((a 0).re * (b 0).re + (a 0).im * (b 0).im) -
      2 * ((a 1).re * (b 1).re + (a 1).im * (b 1).im) := by
  have heq : fderiv ℝ hypR =
      fun x => hypRDerivLin.toContinuousLinearMap x - Complex.imCLM.comp (projR 2) := by
    ext x v
    simp [fderiv_hypR, hypRDerivLin]
  unfold realHessian
  rw [heq, (hypRDerivLin.toContinuousLinearMap.hasFDerivAt.sub_const _).fderiv]
  change (hypRDeriv a + Complex.imCLM.comp (projR 2)) b = _
  simp only [add_apply, hypRDeriv_apply,
    ContinuousLinearMap.comp_apply, Complex.imCLM_apply, projR,
    ContinuousLinearMap.coe_restrictScalars', PiLp.proj_apply]
  ring

private lemma complexHessian_hypR (p : Coordinates 3) (j k : Fin 3) :
    complexHessian hypR p j k =
      if j = 0 ∧ k = 0 then 1 else if j = 1 ∧ k = 1 then -1 else 0 := by
  rw [complexHessian_apply, realHessian_hypR, realHessian_hypR,
    realHessian_hypR, realHessian_hypR]
  fin_cases j <;> fin_cases k <;>
    simp [Complex.I_im] <;>
    norm_num

private lemma levi_hypR_eq (p u v : Coordinates 3) :
    ∑ j, ∑ k, conj (u k) * complexHessian hypR p j k * v j =
      conj (u 0) * v 0 - conj (u 1) * v 1 := by
  simp only [Fin.sum_univ_three, complexHessian_hypR]
  norm_num
  ring

private lemma barDerivAlong_hypR (p v : Coordinates 3) :
    barDerivAlong (fun z => (hypR z : ℂ)) v p =
      p 0 * conj (v 0) - p 1 * conj (v 1) - (I / 2) * conj (v 2) := by
  have hd : HasFDerivAt (fun z => (hypR z : ℂ))
      (Complex.ofRealCLM.comp (hypRDeriv p)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_hypR p)
  rw [barDerivAlong, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    hypRDeriv_apply, PiLp.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  apply Complex.ext <;> simp <;> ring

private lemma mem_tangent_hypR_iff (p v : Coordinates 3) :
    barDerivAlong (fun z => (hypR z : ℂ)) v p = 0 ↔
      v 2 = 2 * I * (conj (p 0) * v 0 - conj (p 1) * v 1) := by
  rw [barDerivAlong_hypR]
  constructor
  · intro h
    have hconj : conj (v 2) = -2 * I * (p 0 * conj (v 0) - p 1 * conj (v 1)) := by
      have h1 : (I / 2) * conj (v 2) = p 0 * conj (v 0) - p 1 * conj (v 1) :=
        (sub_eq_zero.mp h).symm
      have h2 := congr_arg (fun w : ℂ => (-2 * I) * w) h1
      dsimp only at h2
      have hI : (-2 * I) * (I / 2) = (1 : ℂ) := by
        calc (-2 * I) * (I / 2) = -(I * I) := by ring
        _ = 1 := by simp [I_mul_I]
      rw [← mul_assoc, hI, one_mul] at h2
      exact h2
    have h3 := congr_arg (starRingEnd ℂ) hconj
    rw [conj_conj] at h3
    simp only [map_mul, map_sub, map_neg, map_ofNat, conj_I, conj_conj] at h3
    rw [h3]
    ring
  · intro h
    rw [h]
    simp only [map_mul, map_sub, map_ofNat, conj_I, conj_conj]
    calc p 0 * conj (v 0) - p 1 * conj (v 1) -
          I / 2 * (2 * -I * (p 0 * conj (v 0) - p 1 * conj (v 1)))
        = (1 + I * I) * (p 0 * conj (v 0) - p 1 * conj (v 1)) := by ring
      _ = 0 := by simp [I_mul_I]

private lemma isLocalDefiningFunction_hypR (p : Coordinates 3) (hp : hypR p = 0) :
    Manifold.IsLocalDefiningFunction 𝓘(ℝ, Coordinates 3) {z | hypR z < 0} p Set.univ hypR := by
  refine ⟨isOpen_univ, Set.mem_univ p, contDiff_hypR.contMDiff.contMDiffOn, hp, ?_,
    fun _ _ => Iff.rfl⟩
  intro hzero
  have hfd : hypRDeriv p = 0 := by
    have := (hasFDerivAt_hypR p).hasMFDerivAt.mfderiv
    rw [hzero] at this
    exact this.symm
  have heval : hypRDeriv p !₂[0, 0, I] = 0 := by
    rw [hfd]
    rfl
  rw [hypRDeriv_apply] at heval
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at heval

private lemma coord_norm_sq_eq (z : Coordinates 3) :
    ‖z‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

private lemma vec_eq_single_add (a b : ℂ) :
    (!₂[a, b, 0] : Coordinates 3) =
      a • EuclideanSpace.single (0 : Fin 3) 1 + b • EuclideanSpace.single (1 : Fin 3) 1 := by
  ext j
  fin_cases j <;> simp

private lemma analytic_zero_on_plane_local
    {X : Set (Coordinates 3)} (hX : IsAnalyticSet 3 (Coordinates 3) X)
    (hL : ∀ θ : ℝ, Set.range (fun s : ℂ => !₂[exp (I * θ) * s, s, 0]) ⊆ X) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ z : Coordinates 3, z 2 = 0 → ‖z‖ < δ → z ∈ X := by
  obtain ⟨U, h0U, -, r, f, hf, hXU⟩ := hX 0
  have hU_open : IsOpen (U : Set (Coordinates 3)) := U.isOpen
  have hU_img :
      (extChartAt 𝓘(ℂ, Coordinates 3) (0 : Coordinates 3)) '' (U : Set (Coordinates 3)) =
      (U : Set (Coordinates 3)) := by
    simp
  rw [hU_img] at hf
  have hXU' : X ∩ (U : Set (Coordinates 3)) =
      {z | z ∈ (U : Set (Coordinates 3)) ∧ ∀ i, f i z = 0} := by
    simpa [extChartAt_model_space_eq_id] using hXU
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  refine ⟨δ / 3, by positivity, ?_⟩
  intro z hz2 hz_norm
  have hzU : z ∈ (U : Set (Coordinates 3)) := hball (by
    rw [Metric.mem_ball, dist_zero_right]
    linarith)
  have hfz : ∀ i : Fin r, f i z = 0 := by
    intro i
    have hstep1 : ∀ (s w : ℂ), ‖s‖ < δ / 2 → ‖w‖ < 3 / 2 →
        f i (!₂[w * s, s, 0]) = 0 := by
      intro s w hs hw
      let γ : ℂ → Coordinates 3 := fun u => !₂[u * s, s, 0]
      let V : Set ℂ := Metric.ball (0 : ℂ) (3 / 2)
      have hγ_mem : ∀ u ∈ V, γ u ∈ (U : Set (Coordinates 3)) := by
        intro u hu
        rw [Metric.mem_ball, dist_zero_right] at hu
        apply hball
        rw [Metric.mem_ball, dist_zero_right]
        have hnsq : ‖γ u‖ ^ 2 < δ ^ 2 := by
          rw [coord_norm_sq_eq]
          have h0 : γ u 0 = u * s := rfl
          have h1 : γ u 1 = s := rfl
          have h2 : γ u 2 = 0 := rfl
          rw [h0, h1, h2, norm_mul, norm_zero]
          have hu2 : ‖u‖ ^ 2 < 9 / 4 := by nlinarith [norm_nonneg u]
          have hs2 : ‖s‖ ^ 2 < δ ^ 2 / 4 := by nlinarith [norm_nonneg s]
          nlinarith [sq_nonneg ‖s‖]
        nlinarith [norm_nonneg (γ u), hδ_pos]
      have hγ_diff : ContDiff ℂ ∞ γ := by
        have hγ_eq : γ = fun u : ℂ =>
            (u * s) • EuclideanSpace.single (0 : Fin 3) 1 +
            s • EuclideanSpace.single (1 : Fin 3) 1 := by
          funext u; exact vec_eq_single_add _ _
        rw [hγ_eq]
        exact ((contDiff_id.mul contDiff_const).smul contDiff_const).add contDiff_const
      have hcomp_an : AnalyticOnNhd ℂ (fun u => f i (γ u)) V := by
        rw [Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball]
        exact ((hf i).comp hγ_diff.contDiffOn hγ_mem).differentiableOn (by simp)
      have h1_mem : (1 : ℂ) ∈ V := by
        rw [Metric.mem_ball, dist_zero_right]; norm_num
      have hfreq : ∃ᶠ u in 𝓝[≠] (1 : ℂ), f i (γ u) = 0 := by
        rw [Filter.frequently_iff]
        intro W hW
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hW
        obtain ⟨W₀, hW₀, hsub⟩ := hW
        have htend :
            Filter.Tendsto (fun n : ℕ => exp (I * (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)))
            Filter.atTop (𝓝 (1 : ℂ)) := by
          have hr : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
              Filter.atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hc : Filter.Tendsto (fun n : ℕ => (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ))
              Filter.atTop (𝓝 (0 : ℂ)) :=
            (Complex.continuous_ofReal.tendsto 0).comp hr
          have h0 : Filter.Tendsto (fun n : ℕ => I * (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ))
              Filter.atTop (𝓝 (0 : ℂ)) := by
            have := Filter.Tendsto.const_mul I hc
            rwa [mul_zero] at this
          have hcomp := (Complex.continuous_exp.tendsto 0).comp h0
          rw [Complex.exp_zero] at hcomp
          exact hcomp
        have hevW₀ : ∀ᶠ n : ℕ in Filter.atTop,
            exp (I * (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) ∈ W₀ := htend.eventually hW₀
        have hevBnd : ∀ᶠ n : ℕ in Filter.atTop,
            0 < (1 : ℝ) / ((n : ℝ) + 1) ∧ (1 : ℝ) / ((n : ℝ) + 1) < 2 * Real.pi :=
          Filter.eventually_atTop.mpr ⟨1, fun n _ => by
            have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            exact ⟨by positivity, by linarith [Real.pi_gt_three]⟩⟩
        obtain ⟨n, hnW₀, hnpi⟩ := (hevW₀.and hevBnd).exists
        let θ : ℝ := 1 / ((n : ℝ) + 1)
        have hnW₀' : exp (I * (θ : ℂ)) ∈ W₀ := hnW₀
        have hne1 : exp (I * θ) ≠ 1 := by
          intro heq
          rw [Complex.exp_eq_one_iff] at heq
          obtain ⟨k, hk⟩ := heq
          have hk' : (θ : ℂ) = (k : ℂ) * (2 * Real.pi) := by
            apply mul_left_cancel₀ Complex.I_ne_zero
            calc I * (θ : ℂ) = (k : ℂ) * (2 * Real.pi * I) := hk
            _ = I * ((k : ℂ) * (2 * Real.pi)) := by ring
          have hkR : θ = (k : ℝ) * (2 * Real.pi) := by
            exact_mod_cast hk'
          have hpos : (0 : ℝ) < (k : ℝ) := by
            by_contra hle
            push Not at hle
            have : (k : ℝ) * (2 * Real.pi) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg hle (by positivity)
            linarith [hnpi.1]
          have hk_int : (0 : ℤ) < k := by exact_mod_cast hpos
          have hk_ge : (1 : ℤ) ≤ k := by omega
          have hge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
          have hmul : 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) :=
            le_mul_of_one_le_left (by linarith [Real.pi_pos]) hge1
          linarith [hnpi.2]
        refine ⟨exp (I * θ), hsub ⟨hnW₀', hne1⟩, ?_⟩
        have hmemL : γ (exp (I * θ)) ∈
            Set.range (fun s' : ℂ => !₂[exp (I * θ) * s', s', 0]) := ⟨s, rfl⟩
        have hmemU : γ (exp (I * θ)) ∈ (U : Set (Coordinates 3)) :=
          hγ_mem _ (by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp_I_mul_ofReal]
            norm_num)
        have hmemXU : γ (exp (I * θ)) ∈ X ∩ (U : Set (Coordinates 3)) :=
          ⟨hL θ hmemL, hmemU⟩
        rw [hXU'] at hmemXU
        exact hmemXU.2 i
      have hzero := hcomp_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball (0 : ℂ) (3 / 2)).isPreconnected h1_mem hfreq
      exact hzero (by rw [Metric.mem_ball, dist_zero_right]; exact hw)
    have hz0_lt : ‖z 0‖ < δ / 3 := by
      have : ‖z 0‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [coord_norm_sq_eq]; nlinarith [norm_nonneg (z 1), norm_nonneg (z 2)]
      nlinarith [norm_nonneg (z 0), norm_nonneg z, hδ_pos]
    have hz1_lt : ‖z 1‖ < δ / 3 := by
      have : ‖z 1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [coord_norm_sq_eq]; nlinarith [norm_nonneg (z 0), norm_nonneg (z 2)]
      nlinarith [norm_nonneg (z 1), norm_nonneg z, hδ_pos]
    let η : ℂ → Coordinates 3 := fun s => !₂[z 0, s, 0]
    let W : Set ℂ := Metric.ball (0 : ℂ) (δ / 2)
    have hη_mem : ∀ s ∈ W, η s ∈ (U : Set (Coordinates 3)) := by
      intro s hs
      rw [Metric.mem_ball, dist_zero_right] at hs
      apply hball
      rw [Metric.mem_ball, dist_zero_right]
      have hnsq : ‖η s‖ ^ 2 < δ ^ 2 := by
        rw [coord_norm_sq_eq]
        have h0 : η s 0 = z 0 := rfl
        have h1 : η s 1 = s := rfl
        have h2 : η s 2 = 0 := rfl
        rw [h0, h1, h2, norm_zero]
        nlinarith [norm_nonneg (z 0), norm_nonneg s, hδ_pos]
      nlinarith [norm_nonneg (η s), hδ_pos]
    have hη_diff : ContDiff ℂ ∞ η := by
      have hη_eq : η = fun s : ℂ =>
          z 0 • EuclideanSpace.single (0 : Fin 3) 1 +
          s • EuclideanSpace.single (1 : Fin 3) 1 := by
        funext s; exact vec_eq_single_add _ _
      rw [hη_eq]
      exact contDiff_const.add (contDiff_id.smul contDiff_const)
    have hη_an : AnalyticOnNhd ℂ (fun s => f i (η s)) W := by
      rw [Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball]
      exact ((hf i).comp hη_diff.contDiffOn hη_mem).differentiableOn (by simp)
    set s₀ : ℂ := ((5 * δ / 12 : ℝ) : ℂ)
    have hs₀_norm : ‖s₀‖ = 5 * δ / 12 := by
      simp only [s₀, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 5 * δ / 12)]
    have hs₀_mem : s₀ ∈ W := by
      rw [Metric.mem_ball, dist_zero_right, hs₀_norm]; linarith
    have hev_zero : (fun s => f i (η s)) =ᶠ[𝓝 s₀] fun _ => (0 : ℂ) := by
      have hopen_ann : IsOpen {s : ℂ | ‖z 0‖ < ‖s‖ ∧ ‖s‖ < δ / 2} :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have hs₀_ann : s₀ ∈ {s : ℂ | ‖z 0‖ < ‖s‖ ∧ ‖s‖ < δ / 2} := by
        simp only [Set.mem_ofPred_eq, hs₀_norm]; constructor <;> linarith
      filter_upwards [hopen_ann.mem_nhds hs₀_ann] with s hs
      have hs_pos : 0 < ‖s‖ := by linarith [norm_nonneg (z 0), hs.1]
      have hs_ne : s ≠ 0 := norm_pos_iff.mp hs_pos
      have hw_lt : ‖z 0 / s‖ < 3 / 2 := by
        rw [norm_div, div_lt_iff₀ hs_pos]
        linarith [hs.1]
      have := hstep1 s (z 0 / s) hs.2 hw_lt
      simpa [η, div_mul_cancel₀ _ hs_ne] using this
    have hfreq : ∃ᶠ s in 𝓝[≠] s₀, f i (η s) = 0 :=
      (hev_zero.filter_mono nhdsWithin_le_nhds).frequently
    have hz1_mem : z 1 ∈ W := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hzero := hη_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) (δ / 2)).isPreconnected hs₀_mem hfreq hz1_mem
    have hz_eq : η (z 1) = z := by
      ext j
      fin_cases j
      · simp [η]
      · simp [η]
      · simp [η, hz2]
    simpa [hz_eq] using hzero
  have hmemXU : z ∈ X ∩ (U : Set (Coordinates 3)) := by
    rw [hXU']; exact ⟨hzU, hfz⟩
  exact hmemXU.1

/-- **Complex lines on an indefinite hyperquadric.** In $\mathbb C^3$ put
$r(z_1,z_2,w)=|z_1|^2-|z_2|^2-\operatorname{Im} w$ and $M=\{r=0\}$. At each point of $M$,
$r$ is a smooth local defining function for the side $r<0$ with nonzero differential.
On the complex tangent space $\ker\partial r$ the Levi pairing is Hermitian, has trivial
radical and takes both signs on the diagonal.

For every real $\theta$, the line parametrised by $(e^{i\theta}s,s,0)$ for $s\in\mathbb C$
lies in $M$. Every analytic subset of $\mathbb C^3$ containing all these lines contains
the plane $w=0$. This plane is not a subset of $M$, and no analytic subset of $\mathbb C^3$
lying in $M$ contains all the lines. Analyticity here means being a common zero set of
finitely many holomorphic functions locally around each point of the ambient space.

Source: [Jiří Lebl, *Tasty Bits of Several Complex Variables* (Example 6.8.2, p. 197;
Definitions 2.3.5, p. 66, and 6.5.1, p. 182)][lebl2026scv] (not read; unverified). -/
theorem complex_lines_on_indefinite_hyperquadric :
    let r := fun z : Coordinates 3 => ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 - (z 2).im
    let M := {z | r z = 0}
    let T := fun p : Coordinates 3 => {v | barDerivAlong (fun z => (r z : ℂ)) v p = 0}
    let B := fun p u v : Coordinates 3 =>
      ∑ j, ∑ k, conj (u k) * complexHessian r p j k * v j
    let L := fun θ : ℝ => Set.range fun s : ℂ => !₂[exp (I * θ) * s, s, 0]
    let P := {z : Coordinates 3 | z 2 = 0}
    (∀ p ∈ M,
      (∃ U, Manifold.IsLocalDefiningFunction 𝓘(ℝ, Coordinates 3) {z | r z < 0} p U r) ∧
      (∀ u ∈ T p, ∀ v ∈ T p, B p u v = conj (B p v u)) ∧
      (∀ u ∈ T p, (∀ v ∈ T p, B p u v = 0) → u = 0) ∧
      (∃ v ∈ T p, 0 < (B p v v).re) ∧
      (∃ v ∈ T p, (B p v v).re < 0)) ∧
    (∀ θ, L θ ⊆ M) ∧
    (∀ X, IsAnalyticSet 3 (Coordinates 3) X → (∀ θ, L θ ⊆ X) → P ⊆ X) ∧
    ¬ (P ⊆ M) ∧
    ¬ ∃ X, IsAnalyticSet 3 (Coordinates 3) X ∧ X ⊆ M ∧ ∀ θ, L θ ⊆ X := by
  dsimp only
  have hP_sub : ∀ X, IsAnalyticSet 3 (Coordinates 3) X →
      (∀ θ : ℝ, Set.range (fun s : ℂ => !₂[exp (I * θ) * s, s, 0]) ⊆ X) →
      {z : Coordinates 3 | z 2 = 0} ⊆ X := by
    intro X hX hL
    let P : Set (Coordinates 3) := {z | z 2 = 0}
    let Ssub : Set P := {p : P | ∃ ε : ℝ, 0 < ε ∧
      ∀ z ∈ P, ‖z - p.val‖ < ε → z ∈ X}
    have hS_isOpen : IsOpen Ssub := by
      rw [Metric.isOpen_iff]
      rintro ⟨p, hpP⟩ ⟨ε, hε, hεX⟩
      refine ⟨ε, hε, ?_⟩
      rintro ⟨q, hqP⟩ hqp
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hqp
      refine ⟨ε - ‖q - p‖, sub_pos.mpr hqp, fun z hzP hz => hεX z hzP ?_⟩
      calc ‖z - p‖ = ‖(z - q) + (q - p)‖ := by congr 1; abel
        _ ≤ ‖z - q‖ + ‖q - p‖ := norm_add_le _ _
        _ < (ε - ‖q - p‖) + ‖q - p‖ := by linarith
        _ = ε := sub_add_cancel _ _
    have hS_isClosed : IsClosed Ssub := by
      rw [← isOpen_compl_iff, Metric.isOpen_iff]
      rintro ⟨p, hpP⟩ hp_not
      obtain ⟨U, hpU, -, r, f, hf, hXU⟩ := hX p
      have hU_open : IsOpen (U : Set (Coordinates 3)) := U.isOpen
      have hU_img : (extChartAt 𝓘(ℂ, Coordinates 3) p) '' (U : Set (Coordinates 3)) =
          (U : Set (Coordinates 3)) := by
        simp
      rw [hU_img] at hf
      have hXU' : X ∩ (U : Set (Coordinates 3)) =
          {z | z ∈ (U : Set (Coordinates 3)) ∧ ∀ i, f i z = 0} := by
        simpa [extChartAt_model_space_eq_id] using hXU
      obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open p hpU
      refine ⟨ρ, hρ_pos, ?_⟩
      rintro ⟨q, hqP⟩ hqp hqS
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hqp
      apply hp_not
      obtain ⟨ε, hε_pos, hεX⟩ := hqS
      refine ⟨ρ, hρ_pos, fun z hzP hz => ?_⟩
      have hzU : z ∈ (U : Set (Coordinates 3)) := hball (by
        rw [Metric.mem_ball, dist_eq_norm]; exact hz)
      have hmemXU : z ∈ X ∩ (U : Set (Coordinates 3)) := by
        rw [hXU']
        refine ⟨hzU, fun i => ?_⟩
        let γ : ℂ → Coordinates 3 := fun t => q + t • (z - q)
        let V : Set ℂ := γ ⁻¹' Metric.ball p ρ
        have hV_open : IsOpen V := Metric.isOpen_ball.preimage
          (continuous_const.add (continuous_id.smul continuous_const))
        have hV_conv : Convex ℝ V := by
          intro t₁ ht₁ t₂ ht₂ a b ha hb hab
          change γ (a • t₁ + b • t₂) ∈ Metric.ball p ρ
          have hlin : γ (a • t₁ + b • t₂) = a • γ t₁ + b • γ t₂ := by
            have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
            calc γ (a • t₁ + b • t₂)
                = q + ((a : ℂ) * t₁ + (b : ℂ) * t₂) • (z - q) := by
                  simp [γ, Complex.real_smul]
              _ = ((a : ℂ) + (b : ℂ)) • q +
                    ((a : ℂ) * t₁ + (b : ℂ) * t₂) • (z - q) := by
                  rw [habC, one_smul]
              _ = (a : ℂ) • (q + t₁ • (z - q)) + (b : ℂ) • (q + t₂ • (z - q)) := by
                  module
              _ = a • γ t₁ + b • γ t₂ := by
                  simp [γ]
          rw [hlin]
          exact convex_ball p ρ ht₁ ht₂ ha hb hab
        have hγ_mem : ∀ t ∈ V, γ t ∈ (U : Set (Coordinates 3)) := fun t ht => hball ht
        have hγ_diff : ContDiff ℂ ∞ γ :=
          contDiff_const.add (contDiff_id.smul contDiff_const)
        have hcomp_an : AnalyticOnNhd ℂ (fun t => f i (γ t)) V := by
          rw [Complex.analyticOnNhd_iff_differentiableOn hV_open]
          exact ((hf i).comp hγ_diff.contDiffOn hγ_mem).differentiableOn (by simp)
        have h0V : (0 : ℂ) ∈ V := by
          change γ 0 ∈ Metric.ball p ρ
          simpa [γ, Metric.mem_ball, dist_eq_norm] using hqp
        have h1V : (1 : ℂ) ∈ V := by
          change γ 1 ∈ Metric.ball p ρ
          simpa [γ, Metric.mem_ball, dist_eq_norm] using hz
        have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℂ), f i (γ t) = 0 := by
          have hev : (fun t => f i (γ t)) =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℂ) := by
            have hopen_small : IsOpen (γ ⁻¹' Metric.ball q ε) :=
              Metric.isOpen_ball.preimage
                (continuous_const.add (continuous_id.smul continuous_const))
            have h0_small : (0 : ℂ) ∈ γ ⁻¹' Metric.ball q ε := by
              change γ 0 ∈ Metric.ball q ε
              simp [γ, hε_pos]
            filter_upwards [hV_open.mem_nhds h0V, hopen_small.mem_nhds h0_small] with t htV htS
            have htP : γ t ∈ P := by
              change (γ t) 2 = 0
              simp [γ, show q 2 = 0 from hqP, show z 2 = 0 from hzP]
            have htX : γ t ∈ X := hεX (γ t) htP (by
              simpa [Metric.mem_ball, dist_eq_norm] using htS)
            have htXU : γ t ∈ X ∩ (U : Set (Coordinates 3)) := ⟨htX, hγ_mem t htV⟩
            rw [hXU'] at htXU
            exact htXU.2 i
          exact (hev.filter_mono nhdsWithin_le_nhds).frequently
        have hzero := hcomp_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
          hV_conv.isPreconnected h0V hfreq h1V
        simpa [γ] using hzero
      exact hmemXU.1
    have h0P : (0 : Coordinates 3) ∈ P := by simp [P]
    have h0S : (⟨0, h0P⟩ : P) ∈ Ssub := by
      obtain ⟨δ, hδ_pos, hδX⟩ := analytic_zero_on_plane_local hX hL
      exact ⟨δ, hδ_pos, fun z hzP hz => hδX z hzP (by simpa using hz)⟩
    have hP_preconn : PreconnectedSpace P := by
      have hsub : IsPreconnected P := by
        have hcont : Continuous (fun ab : ℂ × ℂ => (!₂[ab.1, ab.2, 0] : Coordinates 3)) := by
          have heq : (fun ab : ℂ × ℂ => (!₂[ab.1, ab.2, 0] : Coordinates 3)) =
              fun ab : ℂ × ℂ =>
                ab.1 • EuclideanSpace.single (0 : Fin 3) 1 +
                ab.2 • EuclideanSpace.single (1 : Fin 3) 1 := by
            ext ab j; rw [vec_eq_single_add]
          rw [heq]
          exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
        have himg :
            Set.range (fun ab : ℂ × ℂ => (!₂[ab.1, ab.2, 0] : Coordinates 3)) = P := by
          ext z
          constructor
          · rintro ⟨⟨a, b⟩, rfl⟩; simp [P]
          · intro hz
            refine ⟨(z 0, z 1), ?_⟩
            ext j
            fin_cases j
            · simp
            · simp
            · exact hz.symm
        rw [← himg]
        exact isPreconnected_range hcont
      exact isPreconnected_iff_preconnectedSpace.mp hsub
    have hS_univ : Ssub = Set.univ :=
      (@isClopen_iff P _ hP_preconn Ssub).mp ⟨hS_isClosed, hS_isOpen⟩ |>.resolve_left
        (Set.nonempty_iff_ne_empty.mp ⟨⟨0, h0P⟩, h0S⟩)
    intro z hzP
    have hzS : (⟨z, hzP⟩ : P) ∈ Ssub := by rw [hS_univ]; trivial
    obtain ⟨ε, hε_pos, hεX⟩ := hzS
    exact hεX z hzP (by simpa using hε_pos)
  have hnotPM : ¬ ({z : Coordinates 3 | z 2 = 0} ⊆
      {z : Coordinates 3 | ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 - (z 2).im = 0}) := by
    intro h
    have hz : (!₂[(1 : ℂ), 0, 0] : Coordinates 3) ∈
        {z : Coordinates 3 | ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 - (z 2).im = 0} := h (by simp)
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hz
  refine ⟨?_, ?_, hP_sub, hnotPM, ?_⟩
  · intro p hp
    let vPos : Coordinates 3 := !₂[1, 0, 2 * I * conj (p 0)]
    let vNeg : Coordinates 3 := !₂[0, 1, -2 * I * conj (p 1)]
    have hvPos : barDerivAlong (fun z => (hypR z : ℂ)) vPos p = 0 := by
      rw [mem_tangent_hypR_iff]
      simp [vPos]
    have hvNeg : barDerivAlong (fun z => (hypR z : ℂ)) vNeg p = 0 := by
      rw [mem_tangent_hypR_iff]
      simp [vNeg]
    refine ⟨⟨Set.univ, isLocalDefiningFunction_hypR p hp⟩, ?_, ?_, ?_, ?_⟩
    · intro u _ v _
      change ∑ j, ∑ k, conj (u k) * complexHessian hypR p j k * v j =
        conj (∑ j, ∑ k, conj (v k) * complexHessian hypR p j k * u j)
      rw [levi_hypR_eq, levi_hypR_eq]
      simp [map_sub, map_mul]
      ring
    · intro u hu hrad
      have h0 : u 0 = 0 := by
        have h := hrad vPos hvPos
        change ∑ j, ∑ k, conj (u k) * complexHessian hypR p j k * vPos j = 0 at h
        rw [levi_hypR_eq] at h
        simpa [vPos] using h
      have h1 : u 1 = 0 := by
        have h := hrad vNeg hvNeg
        change ∑ j, ∑ k, conj (u k) * complexHessian hypR p j k * vNeg j = 0 at h
        rw [levi_hypR_eq] at h
        simpa [vNeg] using h
      have h2 : u 2 = 0 := by
        have := (mem_tangent_hypR_iff p u).mp hu
        simpa [h0, h1] using this
      ext j
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
    · refine ⟨vPos, hvPos, ?_⟩
      change 0 < (∑ j, ∑ k, conj (vPos k) * complexHessian hypR p j k * vPos j).re
      rw [levi_hypR_eq]
      simp [vPos]
    · refine ⟨vNeg, hvNeg, ?_⟩
      change (∑ j, ∑ k, conj (vNeg k) * complexHessian hypR p j k * vNeg j).re < 0
      rw [levi_hypR_eq]
      simp [vNeg]
  · intro θ
    rintro _ ⟨s, rfl⟩
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.norm_exp_I_mul_ofReal]
  · rintro ⟨X, hX, hXM, hL⟩
    exact hnotPM ((hP_sub X hX hL).trans hXM)

end Complex
