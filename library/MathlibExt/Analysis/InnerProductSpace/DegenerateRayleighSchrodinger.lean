/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! # Degenerate first-order Rayleigh–Schrödinger perturbation theory -/

open Asymptotics Filter Topology
open scoped BigOperators

namespace WantedExt.Physics

section Complexification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A function `ℂ → E` that is complex-differentiable on an open ball around a real point `t₀`
restricts to a real-analytic function at `t₀`. -/
private lemma analyticAt_real_of_complex_differentiableOn {f : ℂ → E} {t₀ δ : ℝ} (hδ : 0 < δ)
    (hf : DifferentiableOn ℂ f (Metric.ball (t₀ : ℂ) δ)) :
    AnalyticAt ℝ (fun t : ℝ => f (t : ℂ)) t₀ := by
  have hanaC : AnalyticAt ℂ f (t₀ : ℂ) :=
    (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hf
      (t₀ : ℂ) (Metric.mem_ball_self hδ)
  have hanaR : AnalyticAt ℝ f (t₀ : ℂ) := hanaC.restrictScalars
  exact hanaR.comp (Complex.ofRealCLM.analyticAt t₀)

/-- Complexify a real formal multilinear series `p` on `ℝ` with values in a complex Banach space `E`
by taking `q n v = (∏ i, v i) • p n (fun _ => 1)`. -/
private noncomputable def complexifySeries (p : FormalMultilinearSeries ℝ ℝ E) :
    FormalMultilinearSeries ℂ ℂ E :=
  fun n => (ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (p n (fun _ => 1)))

omit [CompleteSpace E] in
private lemma complexifySeries_apply (p : FormalMultilinearSeries ℝ ℝ E) (n : ℕ)
    (v : Fin n → ℂ) :
    complexifySeries p n v = (∏ i, v i) • p n (fun _ => 1) := rfl

omit [CompleteSpace E] in
private lemma complexifySeries_norm_le (p : FormalMultilinearSeries ℝ ℝ E) (n : ℕ) :
    ‖complexifySeries p n‖ ≤ ‖p n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
  rw [complexifySeries_apply, norm_smul, norm_prod]
  have hp : ‖p n (fun _ => (1 : ℝ))‖ ≤ ‖p n‖ := by
    have h := (p n).le_opNorm (fun _ => (1 : ℝ))
    simpa only [norm_one, Finset.prod_const_one, mul_one] using h
  calc (∏ i, ‖v i‖) * ‖p n (fun _ => 1)‖
      ≤ (∏ i, ‖v i‖) * ‖p n‖ :=
        mul_le_mul_of_nonneg_left hp (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = ‖p n‖ * ∏ i, ‖v i‖ := mul_comm _ _

omit [CompleteSpace E] in
private lemma complexifySeries_radius_ge (p : FormalMultilinearSeries ℝ ℝ E) :
    p.radius ≤ (complexifySeries p).radius := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  lift r to NNReal using hr.ne_top
  obtain ⟨C, _, hC⟩ := p.norm_mul_pow_le_of_lt_radius hr
  refine (complexifySeries p).le_radius_of_bound C (r := r) fun n => ?_
  calc ‖complexifySeries p n‖ * (r : ℝ) ^ n
      ≤ ‖p n‖ * (r : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (complexifySeries_norm_le p n) (by positivity)
    _ ≤ C := hC n

/-- Every real-analytic function `A : ℝ → E` at `t₀` extends to a complex-differentiable function
on a complex open ball around `t₀`. -/
private lemma exists_complex_extension_of_analyticAt {A : ℝ → E} {t₀ : ℝ}
    (hA : AnalyticAt ℝ A t₀) :
    ∃ (δ : ℝ) (A_C : ℂ → E), 0 < δ ∧
      DifferentiableOn ℂ A_C (Metric.ball (t₀ : ℂ) δ) ∧
      ∀ t : ℝ, |t - t₀| < δ → A_C (t : ℂ) = A t := by
  obtain ⟨p, r, hpr⟩ := hA
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < r := by
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
    · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hpr.r_pos.ne' hr_top
      refine ⟨r.toReal / 2, half_pos hr_pos, ?_⟩
      conv_rhs => rw [← ENNReal.ofReal_toReal hr_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (half_lt_self hr_pos)
  let q := complexifySeries p
  have hq_rad : ENNReal.ofReal δ < q.radius :=
    lt_of_lt_of_le (lt_of_lt_of_le hδ_lt hpr.r_le) (complexifySeries_radius_ge p)
  let A_C : ℂ → E := fun w => q.sum (w - (t₀ : ℂ))
  have hfps : HasFPowerSeriesOnBall A_C q (t₀ : ℂ) (ENNReal.ofReal δ) := by
    refine ⟨hq_rad.le, ENNReal.ofReal_pos.mpr hδ_pos, fun {y} hy => ?_⟩
    simp only [A_C, add_sub_cancel_left]
    exact q.hasSum (lt_of_lt_of_le hy hq_rad.le)
  have hdiff : DifferentiableOn ℂ A_C (Metric.ball (t₀ : ℂ) δ) := by
    have hball : Metric.ball (t₀ : ℂ) δ = Metric.eball (t₀ : ℂ) (ENNReal.ofReal δ) := by
      ext w; simp [Metric.mem_ball]
    rw [hball]
    exact hfps.analyticOnNhd.differentiableOn
  refine ⟨δ, A_C, hδ_pos, hdiff, fun t ht => ?_⟩
  have hmem_e : (t - t₀ : ℝ) ∈ Metric.eball (0 : ℝ) r := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    exact lt_trans (ENNReal.ofReal_lt_ofReal_iff hδ_pos |>.mpr ht) hδ_lt
  have hsumR : HasSum (fun n => p n (fun _ => t - t₀)) (A t) := by
    have h := hpr.hasSum hmem_e
    simpa [add_sub_cancel] using h
  have hmem_C : ((t : ℂ) - (t₀ : ℂ)) ∈ Metric.eball (0 : ℂ) q.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    have hnorm : ‖(t : ℂ) - (t₀ : ℂ)‖ = |t - t₀| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [← ofReal_norm, hnorm]
    exact lt_trans (ENNReal.ofReal_lt_ofReal_iff hδ_pos |>.mpr ht) hq_rad
  have hsumC : HasSum (fun n => q n (fun _ => (t : ℂ) - (t₀ : ℂ))) (A_C (t : ℂ)) :=
    q.hasSum hmem_C
  have hterm : ∀ n, q n (fun _ => (t : ℂ) - (t₀ : ℂ)) = p n (fun _ => t - t₀) := by
    intro n
    rw [complexifySeries_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : ((t : ℂ) - (t₀ : ℂ)) ^ n = (((t - t₀) ^ n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, Complex.ofReal_pow]
    rw [h1, Complex.coe_smul]
    have h2 : p n (fun _ => t - t₀) = ((t - t₀) ^ n) • p n (fun _ => 1) := by
      have h := (p n).map_smul_univ (fun _ : Fin n => t - t₀) (fun _ : Fin n => (1 : ℝ))
      simpa only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        using h
    rw [h2]
  simp_rw [hterm] at hsumC
  exact hsumC.unique hsumR

end Complexification

section FactorPow

/-- Factor out the leading power of `t` from a nonzero real-analytic function on `(-ε₀, ε₀)`. -/
private lemma analyticOnNhd_factor_pow_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : ℝ → E} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hA : AnalyticOnNhd ℝ A (Set.Ioo (-ε₀) ε₀))
    (hne : ∃ t ∈ Set.Ioo (-ε₀) ε₀, A t ≠ 0) :
    ∃ (k : ℕ) (ε : ℝ) (B : ℝ → E), 0 < ε ∧ ε ≤ ε₀ ∧
      AnalyticOnNhd ℝ B (Set.Ioo (-ε) ε) ∧ B 0 ≠ 0 ∧
      ∀ t ∈ Set.Ioo (-ε) ε, A t = (t ^ k) • B t := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε₀) ε₀ := ⟨by linarith, hε₀⟩
  obtain ⟨p, r, hpr⟩ := hA 0 h0_mem
  have hex_coeff : ∃ n : ℕ, p n (fun _ => 1) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hev : A =ᶠ[𝓝 0] 0 := by
      filter_upwards [Metric.eball_mem_nhds (0 : ℝ) hpr.r_pos] with t ht
      have hsum := hpr.hasSum (by simpa using ht)
      have hzero : ∀ n, p n (fun _ => t) = 0 := by
        intro n
        have h1 : p n (fun _ => t) = (t ^ n) • p n (fun _ => 1) := by
          have h := (p n).map_smul_univ (fun _ : Fin n => t) (fun _ : Fin n => (1 : ℝ))
          simpa only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            using h
        rw [h1, hall n, smul_zero]
      simp_rw [hzero] at hsum
      have := hsum.unique hasSum_zero
      simpa using this
    have hzero_all : Set.EqOn A 0 (Set.Ioo (-ε₀) ε₀) :=
      hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo h0_mem hev
    obtain ⟨t, ht, htne⟩ := hne
    exact htne (hzero_all ht)
  classical
  let k : ℕ := Nat.find hex_coeff
  have hk_ne : p k (fun _ => 1) ≠ 0 := Nat.find_spec hex_coeff
  have hk_min : ∀ n < k, p n (fun _ => 1) = 0 := fun n hn =>
    by_contra fun h => Nat.find_min hex_coeff hn h
  obtain ⟨δ, hδ_pos, hδ_lt_r, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < r ∧ δ ≤ ε₀ := by
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · exact ⟨ε₀, hε₀, ENNReal.ofReal_lt_top, le_rfl⟩
    · refine ⟨min (r.toReal / 2) ε₀,
        lt_min (half_pos (ENNReal.toReal_pos hpr.r_pos.ne' hr_top)) hε₀, ?_, min_le_right _ _⟩
      have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hpr.r_pos.ne' hr_top
      have h1 : min (r.toReal / 2) ε₀ < r.toReal :=
        lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
      conv_rhs => rw [← ENNReal.ofReal_toReal hr_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr h1
  let q : FormalMultilinearSeries ℝ ℝ E :=
    fun m => ContinuousMultilinearMap.mkPiRing ℝ (Fin m) (p (k + m) (fun _ => 1))
  have hq_rad : ENNReal.ofReal δ < q.radius := by
    obtain ⟨δ', hδ'_gt, hδ'_lt⟩ : ∃ δ' : ℝ, δ < δ' ∧ ENNReal.ofReal δ' < r := by
      rcases eq_or_ne r ⊤ with rfl | hr_top
      · exact ⟨δ + 1, by linarith, ENNReal.ofReal_lt_top⟩
      · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hpr.r_pos.ne' hr_top
        have hδ_lt_tr : δ < r.toReal := by
          rw [← ENNReal.ofReal_toReal hr_top] at hδ_lt_r
          exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hδ_lt_r
        refine ⟨(δ + r.toReal) / 2, by linarith, ?_⟩
        conv_rhs => rw [← ENNReal.ofReal_toReal hr_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith)
    have hδ'_pos : 0 < δ' := lt_trans hδ_pos hδ'_gt
    have hrad_ge : ENNReal.ofReal δ' ≤ q.radius := by
      let δ'_nn : NNReal := ⟨δ', hδ'_pos.le⟩
      have hs_r : (δ'_nn : ENNReal) < p.radius := by
        have hcoe : (δ'_nn : ENNReal) = ENNReal.ofReal δ' :=
          (ENNReal.ofReal_eq_coe_nnreal hδ'_pos.le).symm
        rw [hcoe]
        exact lt_of_lt_of_le hδ'_lt hpr.r_le
      obtain ⟨C, _, hC⟩ := p.norm_mul_pow_le_of_lt_radius hs_r
      have hbd : ∀ m, ‖q m‖ * (δ'_nn : ℝ) ^ m ≤ C / δ' ^ k := by
        intro m
        have hq_norm : ‖q m‖ ≤ ‖p (k + m)‖ := by
          refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
          simp only [q, ContinuousMultilinearMap.mkPiRing_apply, norm_smul, Real.norm_eq_abs,
            Finset.abs_prod]
          have hp1 : ‖p (k + m) (fun _ => (1 : ℝ))‖ ≤ ‖p (k + m)‖ := by
            have h := (p (k + m)).le_opNorm (fun _ => (1 : ℝ))
            simpa only [norm_one, Finset.prod_const_one, mul_one] using h
          calc (∏ i, |v i|) * ‖p (k + m) (fun _ => 1)‖
              ≤ (∏ i, |v i|) * ‖p (k + m)‖ :=
                mul_le_mul_of_nonneg_left hp1 (Finset.prod_nonneg fun _ _ => abs_nonneg _)
            _ = ‖p (k + m)‖ * ∏ i, ‖v i‖ := by simp [mul_comm, Real.norm_eq_abs]
        have hδ'_coe : (δ'_nn : ℝ) = δ' := rfl
        rw [le_div_iff₀ (pow_pos hδ'_pos k)]
        calc ‖q m‖ * (δ'_nn : ℝ) ^ m * δ' ^ k
            = ‖q m‖ * (δ'_nn : ℝ) ^ (k + m) := by rw [hδ'_coe, pow_add]; ring
          _ ≤ ‖p (k + m)‖ * (δ'_nn : ℝ) ^ (k + m) :=
              mul_le_mul_of_nonneg_right hq_norm (by positivity)
          _ ≤ C := hC (k + m)
      rw [ENNReal.ofReal_eq_coe_nnreal hδ'_pos.le]
      exact q.le_radius_of_bound (C / δ' ^ k) (r := δ'_nn) hbd
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hδ'_pos).mpr hδ'_gt) hrad_ge
  let B : ℝ → E := fun t => q.sum t
  have hfpsB : HasFPowerSeriesOnBall B q 0 (ENNReal.ofReal δ) := by
    refine ⟨hq_rad.le, ENNReal.ofReal_pos.mpr hδ_pos, fun {y} hy => ?_⟩
    simpa [B] using q.hasSum (lt_of_lt_of_le hy hq_rad.le)
  have hB_ana : AnalyticOnNhd ℝ B (Set.Ioo (-δ) δ) := by
    have hsub : Set.Ioo (-δ) δ ⊆ Metric.eball (0 : ℝ) (ENNReal.ofReal δ) := by
      intro t ht
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
      exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr (abs_lt.mpr ht)
    exact hfpsB.analyticOnNhd.mono hsub
  have hB0 : B 0 ≠ 0 := by
    have h0 : B 0 = p k (fun _ => 1) := by
      have := hfpsB.coeff_zero (fun _ => (1 : ℝ))
      simpa [B, q] using this.symm
    rw [h0]
    exact hk_ne
  refine ⟨k, δ, B, hδ_pos, hδ_le, hB_ana, hB0, fun t ht => ?_⟩
  have ht_r : t ∈ Metric.eball (0 : ℝ) r := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr (abs_lt.mpr ht)) hδ_lt_r
  have ht_q : t ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal δ) := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr (abs_lt.mpr ht)
  have hsumA : HasSum (fun n => p n (fun _ => t)) (A t) := by
    simpa using hpr.hasSum ht_r
  have hsumB : HasSum (fun m => q m (fun _ => t)) (B t) := by
    simpa [B] using hfpsB.hasSum ht_q
  have hsum_tB : HasSum (fun m => (t ^ k) • q m (fun _ => t)) ((t ^ k) • B t) :=
    hsumB.const_smul (t ^ k)
  have hshift : HasSum (fun m => p (k + m) (fun _ => t)) (A t) := by
    rw [← hasSum_nat_add_iff' k] at hsumA
    have hfin : ∑ i ∈ Finset.range k, p i (fun _ => t) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have h1 : p i (fun _ => t) = (t ^ i) • p i (fun _ => 1) := by
        have h := (p i).map_smul_univ (fun _ : Fin i => t) (fun _ : Fin i => (1 : ℝ))
        simpa only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          using h
      rw [h1, hk_min i (Finset.mem_range.mp hi), smul_zero]
    rw [hfin, sub_zero] at hsumA
    convert hsumA using 1
    ext m
    rw [Nat.add_comm]
  have hterm : ∀ m, (t ^ k) • q m (fun _ => t) = p (k + m) (fun _ => t) := by
    intro m
    have h1 : p (k + m) (fun _ => t) = (t ^ (k + m)) • p (k + m) (fun _ => 1) := by
      have h := (p (k + m)).map_smul_univ (fun _ : Fin (k + m) => t)
        (fun _ : Fin (k + m) => (1 : ℝ))
      simpa only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        using h
    rw [h1]
    simp only [q, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_smul, pow_add]
  simp_rw [hterm] at hsum_tB
  exact hshift.unique hsum_tB

end FactorPow

section InvSqrtSeries

/-- Coefficients of `(1 - x)^(-1/2) = ∑' n, invSqrtCoeff n * x ^ n`. -/
private noncomputable def invSqrtCoeff (n : ℕ) : ℝ :=
  Ring.choose ((1 / 2 : ℝ) + n - 1) n

private lemma invSqrtCoeff_zero : invSqrtCoeff 0 = 1 := by
  simp [invSqrtCoeff]

private lemma invSqrtCoeff_succ (n : ℕ) :
    invSqrtCoeff (n + 1) = invSqrtCoeff n * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) := by
  simp only [invSqrtCoeff, Nat.cast_add, Nat.cast_one]
  have h1 : (1 / 2 : ℝ) + ((n : ℝ) + 1) - 1 = ((1 / 2 : ℝ) + n - 1) + 1 := by ring
  rw [h1]
  have hfac1 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd1 := Ring.descPochhammer_eq_factorial_smul_choose (((1 / 2 : ℝ) + n - 1) + 1) (n + 1)
  have hd0 := Ring.descPochhammer_eq_factorial_smul_choose ((1 / 2 : ℝ) + n - 1) n
  simp only [nsmul_eq_mul] at hd1 hd0
  rw [descPochhammer_succ_left, Polynomial.smeval_mul, Polynomial.smeval_X] at hd1
  have hcomp : (Polynomial.comp (descPochhammer ℤ n) (Polynomial.X - 1)).smeval
      (((1 / 2 : ℝ) + n - 1) + 1) =
      (descPochhammer ℤ n).smeval ((1 / 2 : ℝ) + n - 1) := by
    rw [Polynomial.smeval_comp]
    simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one]
  rw [hcomp, hd0] at hd1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hd1
  have hnp1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2np2 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp at hd1 ⊢
  nlinarith

private lemma invSqrtCoeff_nonneg_and_le_one (n : ℕ) :
    0 ≤ invSqrtCoeff n ∧ invSqrtCoeff n ≤ 1 := by
  induction n with
  | zero => rw [invSqrtCoeff_zero]; exact ⟨zero_le_one, le_rfl⟩
  | succ n ih =>
    rw [invSqrtCoeff_succ]
    have hfac_nn : 0 ≤ (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) := by positivity
    have hfac_le : (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact ⟨mul_nonneg ih.1 hfac_nn,
      calc invSqrtCoeff n * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2))
          ≤ 1 * 1 := mul_le_mul ih.2 hfac_le hfac_nn zero_le_one
        _ = 1 := one_mul 1⟩

private noncomputable def invSqrtSeries (𝔸 : Type*) [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] :
    FormalMultilinearSeries ℂ 𝔸 𝔸 :=
  FormalMultilinearSeries.ofScalars 𝔸 (fun n => (invSqrtCoeff n : ℂ))

private noncomputable def invSqrtOneSub {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    (X : 𝔸) : 𝔸 :=
  ∑' n : ℕ, (invSqrtCoeff n : ℂ) • X ^ n

private lemma invSqrtSeries_norm_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] (n : ℕ) :
    ‖invSqrtSeries 𝔸 n‖ ≤ max 1 ‖(1 : 𝔸)‖ := by
  have hM_nn : 0 ≤ max (1 : ℝ) ‖(1 : 𝔸)‖ := le_trans zero_le_one (le_max_left _ _)
  refine ContinuousMultilinearMap.opNorm_le_bound hM_nn fun v => ?_
  simp only [invSqrtSeries, FormalMultilinearSeries.ofScalars,
    smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
    norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hcb := invSqrtCoeff_nonneg_and_le_one n
  rw [abs_of_nonneg hcb.1]
  have hprod : ‖(List.ofFn v).prod‖ ≤ max 1 ‖(1 : 𝔸)‖ * ∏ i, ‖v i‖ := by
    have hlist : ∀ l : List 𝔸, ‖l.prod‖ ≤ max 1 ‖(1 : 𝔸)‖ * (l.map (‖·‖)).prod := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.prod_cons, List.map_cons]
        calc ‖a * t.prod‖ ≤ ‖a‖ * ‖t.prod‖ := norm_mul_le a t.prod
          _ ≤ ‖a‖ * (max 1 ‖(1 : 𝔸)‖ * (t.map (‖·‖)).prod) :=
            mul_le_mul_of_nonneg_left ih (norm_nonneg a)
          _ = max 1 ‖(1 : 𝔸)‖ * (‖a‖ * (t.map (‖·‖)).prod) := by ring
    simpa [List.map_ofFn, List.prod_ofFn] using hlist (List.ofFn v)
  calc invSqrtCoeff n * ‖(List.ofFn v).prod‖
      ≤ 1 * (max 1 ‖(1 : 𝔸)‖ * ∏ i, ‖v i‖) :=
        mul_le_mul hcb.2 hprod (norm_nonneg _) zero_le_one
    _ = max 1 ‖(1 : 𝔸)‖ * ∏ i, ‖v i‖ := one_mul _

private lemma invSqrtSeries_radius_ge_one {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] :
    1 ≤ (invSqrtSeries 𝔸).radius := by
  refine (invSqrtSeries 𝔸).le_radius_of_bound (max 1 ‖(1 : 𝔸)‖) (r := 1) fun n => ?_
  simpa using invSqrtSeries_norm_le (𝔸 := 𝔸) n

private lemma summable_invSqrtOneSub {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] {X : 𝔸} (hX : ‖X‖ < 1) :
    Summable (fun n : ℕ => (invSqrtCoeff n : ℂ) • X ^ n) := by
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => ‖X‖ ^ n)
    (summable_geometric_of_lt_one (norm_nonneg X) hX) ?_
  have hev : ∀ᶠ n : ℕ in cofinite, n ≠ 0 :=
    Filter.eventually_cofinite.mpr (by simp)
  filter_upwards [hev] with n hn
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (invSqrtCoeff_nonneg_and_le_one n).1]
  calc invSqrtCoeff n * ‖X ^ n‖
      ≤ 1 * ‖X‖ ^ n :=
        mul_le_mul (invSqrtCoeff_nonneg_and_le_one n).2 (norm_pow_le' X (Nat.pos_of_ne_zero hn))
          (norm_nonneg _) zero_le_one
    _ = ‖X‖ ^ n := one_mul _

private lemma hasFPowerSeriesOnBall_invSqrtOneSub {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] :
    HasFPowerSeriesOnBall (invSqrtOneSub (𝔸 := 𝔸)) (invSqrtSeries 𝔸) 0 1 := by
  refine ⟨invSqrtSeries_radius_ge_one, zero_lt_one, fun {X} hX => ?_⟩
  rw [zero_add]
  have hnorm : ‖X‖ < 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_one, ← ofReal_norm] at hX
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hX
  have hterm : ∀ n, invSqrtSeries 𝔸 n (fun _ => X) = (invSqrtCoeff n : ℂ) • X ^ n := by
    intro n
    simp [invSqrtSeries, FormalMultilinearSeries.ofScalars]
  simp_rw [hterm]
  exact (summable_invSqrtOneSub hnorm).hasSum

private lemma analyticAt_invSqrtOneSub_real {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] {X : 𝔸} (hX : ‖X‖ < 1) :
    AnalyticAt ℝ (invSqrtOneSub (𝔸 := 𝔸)) X := by
  have hmem : X ∈ Metric.eball (0 : 𝔸) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_one, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hX
  exact (hasFPowerSeriesOnBall_invSqrtOneSub.analyticOnNhd X hmem).restrictScalars

private lemma invSqrtOneSub_zero {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] :
    invSqrtOneSub (0 : 𝔸) = 1 := by
  unfold invSqrtOneSub
  rw [tsum_eq_single 0]
  · simp [invSqrtCoeff_zero]
  · intro n hn; simp [zero_pow hn]

private lemma invSqrtOneSub_commute {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] {X Y : 𝔸} (hX : ‖X‖ < 1) (hXY : X * Y = Y * X) :
    invSqrtOneSub X * Y = Y * invSqrtOneSub X := by
  have hs := (summable_invSqrtOneSub hX).hasSum
  have h1 : HasSum (fun n => ((invSqrtCoeff n : ℂ) • X ^ n) * Y) (invSqrtOneSub X * Y) :=
    hs.mul_right Y
  have h2 : HasSum (fun n => Y * ((invSqrtCoeff n : ℂ) • X ^ n)) (Y * invSqrtOneSub X) :=
    hs.mul_left Y
  have heq : ∀ n, ((invSqrtCoeff n : ℂ) • X ^ n) * Y = Y * ((invSqrtCoeff n : ℂ) • X ^ n) := by
    intro n
    rw [smul_mul_assoc, mul_smul_comm]
    congr 1
    exact Commute.pow_left hXY n
  simp_rw [heq] at h1
  exact h1.unique h2

private lemma invSqrtOneSub_apply_eigenvector {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {X : ℋ →L[ℂ] ℋ} (hX : ‖X‖ < 1)
    {v : ℋ} {lam : ℝ} (hv : X v = (lam : ℂ) • v) (hlam : |lam| < 1) :
    invSqrtOneSub X v = ((1 / (1 - lam) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • v := by
  have hs : HasSum (fun n => ((invSqrtCoeff n : ℂ) • X ^ n) v) (invSqrtOneSub X v) :=
    ((summable_invSqrtOneSub hX).hasSum).map (ContinuousLinearMap.apply ℂ ℋ v) (by fun_prop)
  have hpow : ∀ n : ℕ, (X ^ n) v = ((lam ^ n : ℝ) : ℂ) • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul,
        pow_succ', Complex.ofReal_mul, mul_comm]
  have hterm : ∀ n, ((invSqrtCoeff n : ℂ) • X ^ n) v =
      ((invSqrtCoeff n * lam ^ n : ℝ) : ℂ) • v := by
    intro n
    rw [smul_apply, hpow n, smul_smul, Complex.ofReal_mul]
  simp_rw [hterm] at hs
  have hreal_fps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)
  have hmem : lam ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlam
  have hreal_sum : HasSum (fun n => invSqrtCoeff n * lam ^ n) (1 / (1 - lam) ^ (1 / 2 : ℝ)) := by
    have h := hreal_fps.hasSum hmem
    simpa [invSqrtCoeff, FormalMultilinearSeries.ofScalars] using h
  have hvec_sum : HasSum (fun n => ((invSqrtCoeff n * lam ^ n : ℝ) : ℂ) • v)
      (((1 / (1 - lam) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • v) := by
    have h1 := hreal_sum.map Complex.ofRealCLM Complex.ofRealCLM.continuous
    exact h1.smul_const v
  exact hs.unique hvec_sum

private lemma invSqrtOneSub_isSymmetric_and_sq_mul {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [FiniteDimensional ℂ ℋ] {X : ℋ →L[ℂ] ℋ}
    (hX_sym : X.toLinearMap.IsSymmetric) (hX : ‖X‖ < 1) :
    (invSqrtOneSub X).toLinearMap.IsSymmetric ∧
    invSqrtOneSub X * invSqrtOneSub X * (1 - X) = 1 := by
  have : CompleteSpace ℋ := FiniteDimensional.completeSpace ℂ ℋ
  let b := hX_sym.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl
  let ev := hX_sym.eigenvalues (n := Module.finrank ℂ ℋ) rfl
  have hact : ∀ i, invSqrtOneSub X (b i) = ((1 / (1 - ev i) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • b i := by
    intro i
    have hev : X (b i) = (ev i : ℂ) • b i := hX_sym.apply_eigenvectorBasis rfl i
    have hnorm_ev : |ev i| < 1 := by
      have h1 : ‖(ev i : ℂ) • b i‖ = |ev i| := by
        rw [norm_smul, b.orthonormal.1 i, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h2 : ‖X (b i)‖ ≤ ‖X‖ := by
        simpa [b.orthonormal.1 i] using X.le_opNorm (b i)
      rw [← h1, ← hev]
      exact lt_of_le_of_lt h2 hX
    exact invSqrtOneSub_apply_eigenvector hX hev hnorm_ev
  constructor
  · intro u v
    rw [← b.sum_repr' u, ← b.sum_repr' v]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      ContinuousLinearMap.coe_coe, hact]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : j = i
    · subst hij; simp only [Complex.conj_ofReal]; ring
    · simp [b.orthonormal.2 hij]
  · ext v
    rw [← b.sum_repr' v]
    simp only [map_sum, map_smul, one_apply_eq_self]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hev : X (b i) = (ev i : ℂ) • b i := hX_sym.apply_eigenvectorBasis rfl i
    have hnorm_ev : |ev i| < 1 := by
      have h1 : ‖(ev i : ℂ) • b i‖ = |ev i| := by
        rw [norm_smul, b.orthonormal.1 i, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h2 : ‖X (b i)‖ ≤ ‖X‖ := by
        simpa [b.orthonormal.1 i] using X.le_opNorm (b i)
      rw [← h1, ← hev]
      exact lt_of_le_of_lt h2 hX
    have h1sub_pos : 0 < 1 - ev i := by linarith [(abs_lt.mp hnorm_ev).2]
    simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, hev, map_sub, map_smul, hact]
    rw [smul_smul, smul_smul, ← sub_smul]
    have hsc : ((1 / (1 - ev i) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((1 / (1 - ev i) ^ (1 / 2 : ℝ) : ℝ) : ℂ) -
        (ev i : ℂ) * (((1 / (1 - ev i) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          ((1 / (1 - ev i) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) = 1 := by
      have hreal : (1 / (1 - ev i) ^ (1 / 2 : ℝ)) * (1 / (1 - ev i) ^ (1 / 2 : ℝ)) -
          ev i * ((1 / (1 - ev i) ^ (1 / 2 : ℝ)) * (1 / (1 - ev i) ^ (1 / 2 : ℝ))) = 1 := by
        have hsq : ((1 - ev i) ^ (1 / 2 : ℝ)) * ((1 - ev i) ^ (1 / 2 : ℝ)) = 1 - ev i := by
          rw [← Real.rpow_add h1sub_pos]; norm_num
        have hpos_r : (1 - ev i) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1sub_pos _).ne'
        field_simp
        linarith
      exact_mod_cast hreal
    rw [hsc, one_smul]

end InvSqrtSeries

section RieszKato

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [FiniteDimensional ℂ ℋ]

omit [FiniteDimensional ℂ ℋ] in
private lemma opNorm_pow_le (X : ℋ →L[ℂ] ℋ) (n : ℕ) : ‖X ^ n‖ ≤ ‖X‖ ^ n := by
  cases n with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ n => exact norm_pow_le' X (Nat.succ_pos n)

/-- If `T` is Hermitian and `z ∈ ℂ` stays at distance at least `r > 0` from every eigenvalue of `T`,
then `z • 1 - T` is a unit with `‖(z • 1 - T)⁻¹‖ ≤ 1 / r`. -/
private lemma isUnit_sub_symmetric {T : ℋ →L[ℂ] ℋ} (hT : T.toLinearMap.IsSymmetric)
    {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ i : Fin (Module.finrank ℂ ℋ), r ≤ ‖z - (hT.eigenvalues rfl i : ℂ)‖) :
    IsUnit (z • (1 : ℋ →L[ℂ] ℋ) - T) ∧ ‖Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - T)‖ ≤ 1 / r := by
  let b := hT.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl
  let ev := hT.eigenvalues (n := Module.finrank ℂ ℋ) rfl
  let Rlin : ℋ →ₗ[ℂ] ℋ :=
    { toFun := fun v => ∑ i, ((z - (ev i : ℂ))⁻¹ * b.repr v i) • b i
      map_add' := fun u v => by
        simp only [map_add, WithLp.ofLp_add, Pi.add_apply, mul_add, add_smul,
          Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring_nf }
  let R : ℋ →L[ℂ] ℋ := Rlin.toContinuousLinearMap
  have hR_bi : ∀ i, R (b i) = (z - (ev i : ℂ))⁻¹ • b i := by
    intro i
    change ∑ j, ((z - (ev j : ℂ))⁻¹ * b.repr (b i) j) • b j = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [b.repr_self, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hT_bi : ∀ i, T (b i) = (ev i : ℂ) • b i := hT.apply_eigenvectorBasis rfl
  have hne : ∀ i, z - (ev i : ℂ) ≠ 0 := fun i h0 => by
    have := hsep i; rw [h0, norm_zero] at this; linarith
  have hmul_l : R * (z • (1 : ℋ →L[ℂ] ℋ) - T) = 1 := by
    ext v
    rw [← b.sum_repr' v]
    simp only [map_sum, map_smul, one_apply_eq_self]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self, hT_bi, ← sub_smul,
      map_smul, hR_bi, smul_smul, mul_inv_cancel₀ (hne i), one_smul]
  have hmul_r : (z • (1 : ℋ →L[ℂ] ℋ) - T) * R = 1 := by
    ext v
    rw [← b.sum_repr' v]
    simp only [map_sum, map_smul, one_apply_eq_self]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [mul_apply_eq_comp, hR_bi, map_smul, sub_apply, smul_apply, one_apply_eq_self,
      hT_bi, ← sub_smul, smul_smul, inv_mul_cancel₀ (hne i), one_smul]
  let u : (ℋ →L[ℂ] ℋ)ˣ := ⟨_, R, hmul_r, hmul_l⟩
  have hu : IsUnit (z • (1 : ℋ →L[ℂ] ℋ) - T) := ⟨u, rfl⟩
  have hinv : Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - T) = R := Ring.inverse_unit u
  refine ⟨hu, ?_⟩
  rw [hinv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hsq : ‖R v‖ ^ 2 ≤ ((1 / r) * ‖v‖) ^ 2 := by
    have hRv : R v = ∑ i, ((z - (ev i : ℂ))⁻¹ * b.repr v i) • b i := rfl
    rw [← b.repr.norm_map (R v), EuclideanSpace.norm_sq_eq]
    have hsum_R : ∑ i, ‖b.repr (R v) i‖ ^ 2 =
        ∑ i, ‖(z - (ev i : ℂ))⁻¹‖ ^ 2 * ‖b.repr v i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [b.repr_apply_apply, hRv, inner_sum, Finset.sum_eq_single i]
      · simp [inner_smul_right, b.orthonormal.1 i, mul_pow]
      · intro j _ hji; simp [inner_smul_right, b.orthonormal.2 (Ne.symm hji)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum_R]
    have hv_sq : ‖v‖ ^ 2 = ∑ i, ‖b.repr v i‖ ^ 2 := by
      rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
    rw [mul_pow, hv_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hinv_le : ‖(z - (ev i : ℂ))⁻¹‖ ≤ 1 / r := by
      rw [norm_inv, one_div]
      exact inv_anti₀ hr (hsep i)
    exact pow_le_pow_left₀ (norm_nonneg _) hinv_le 2
  nlinarith [norm_nonneg (R v), mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / r) (norm_nonneg v)]

/-- Neumann-series perturbation of an invertible operator: if `a` is a unit and
`‖b‖ * ‖a⁻¹‖ ≤ 1 / 2`, then `a - b` is a unit with `‖(a - b)⁻¹‖ ≤ 2 * ‖a⁻¹‖`. -/
private lemma isUnit_sub_of_norm_mul_le_half {a b : ℋ →L[ℂ] ℋ} (ha : IsUnit a)
    (hsmall : ‖b‖ * ‖Ring.inverse a‖ ≤ 1 / 2) :
    IsUnit (a - b) ∧ ‖Ring.inverse (a - b)‖ ≤ 2 * ‖Ring.inverse a‖ := by
  have : CompleteSpace ℋ := FiniteDimensional.completeSpace ℂ ℋ
  have : CompleteSpace (ℋ →L[ℂ] ℋ) := inferInstance
  let x : ℋ →L[ℂ] ℋ := Ring.inverse a * b
  have hx_le : ‖x‖ ≤ 1 / 2 := calc
    ‖x‖ ≤ ‖Ring.inverse a‖ * ‖b‖ := norm_mul_le _ _
    _ = ‖b‖ * ‖Ring.inverse a‖ := mul_comm _ _
    _ ≤ 1 / 2 := hsmall
  have hx_lt : ‖x‖ < 1 := lt_of_le_of_lt hx_le (by norm_num)
  have hsum_norm : Summable (fun n : ℕ => ‖x ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (opNorm_pow_le x)
      (summable_geometric_of_lt_one (norm_nonneg x) hx_lt)
  have hsum : Summable (fun n : ℕ => x ^ n) := hsum_norm.of_norm
  let s : ℋ →L[ℂ] ℋ := ∑' n : ℕ, x ^ n
  have hs_l : (1 - x) * s = 1 := by
    have h1 : HasSum (fun n : ℕ => x ^ n) s := hsum.hasSum
    have h2 : HasSum (fun n : ℕ => x * x ^ n) (x * s) := h1.mul_left x
    have hsub : HasSum (fun n : ℕ => x ^ n - x * x ^ n) (s - x * s) := h1.sub h2
    have htele : HasSum (fun n : ℕ => x ^ n - x ^ (n + 1)) (1 : ℋ →L[ℂ] ℋ) := by
      rw [hasSum_iff_tendsto_nat_of_summable_norm]
      · have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (x ^ n - x ^ (n + 1)) = 1 - x ^ N := by
          intro N
          induction N with
          | zero => simp
          | succ N ih => rw [Finset.sum_range_succ, ih]; abel
        simp_rw [hpart]
        have hx0 : Tendsto (fun N : ℕ => x ^ N) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr <|
            squeeze_zero (fun _ => norm_nonneg _) (opNorm_pow_le x)
              (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg x) hx_lt)
        simpa using tendsto_const_nhds.sub hx0
      · exact (hsum_norm.add (hsum_norm.comp_injective Nat.succ_injective)).of_nonneg_of_le
          (fun _ => norm_nonneg _) (fun n => norm_sub_le _ _)
    have heq : (fun n : ℕ => x ^ n - x * x ^ n) = (fun n : ℕ => x ^ n - x ^ (n + 1)) := by
      ext n; rw [pow_succ']
    rw [heq] at hsub
    have hval := hsub.unique htele
    rw [sub_mul, one_mul]
    exact hval
  have hs_r : s * (1 - x) = 1 := by
    have h1 : HasSum (fun n : ℕ => x ^ n) s := hsum.hasSum
    have hcomm : s * x = x * s :=
      (h1.mul_right x).unique (by simpa [← pow_succ, ← pow_succ'] using h1.mul_left x)
    rw [mul_sub, mul_one, hcomm]
    simpa [sub_mul, one_mul] using hs_l
  have hfac : a - b = a * (1 - x) := by
    rw [mul_sub, mul_one, ← mul_assoc, Ring.mul_inverse_cancel _ ha, one_mul]
  let R : ℋ →L[ℂ] ℋ := s * Ring.inverse a
  have hmul_r : (a - b) * R = 1 := by
    rw [hfac, mul_assoc, ← mul_assoc (1 - x), hs_l, one_mul, Ring.mul_inverse_cancel _ ha]
  have hmul_l : R * (a - b) = 1 := by
    rw [hfac, ← mul_assoc, mul_assoc s, Ring.inverse_mul_cancel _ ha, mul_one, hs_r]
  let u : (ℋ →L[ℂ] ℋ)ˣ := ⟨_, R, hmul_r, hmul_l⟩
  have hu : IsUnit (a - b) := ⟨u, rfl⟩
  have hinv : Ring.inverse (a - b) = R := Ring.inverse_unit u
  refine ⟨hu, ?_⟩
  rw [hinv]
  have hs_norm : ‖s‖ ≤ 2 := by
    have hle := norm_tsum_le_tsum_norm hsum_norm
    have hsum_le : ∑' n : ℕ, ‖x ^ n‖ ≤ ∑' n : ℕ, ‖x‖ ^ n :=
      hsum_norm.tsum_le_tsum (opNorm_pow_le x) (summable_geometric_of_lt_one (norm_nonneg x) hx_lt)
    rw [tsum_geometric_of_lt_one (norm_nonneg x) hx_lt] at hsum_le
    have hinv2 : (1 - ‖x‖)⁻¹ ≤ 2 := by
      have : (1 / 2 : ℝ) ≤ 1 - ‖x‖ := by linarith
      calc (1 - ‖x‖)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
        _ = 2 := by norm_num
    exact le_trans hle (le_trans hsum_le hinv2)
  calc ‖s * Ring.inverse a‖ ≤ ‖s‖ * ‖Ring.inverse a‖ := norm_mul_le _ _
    _ ≤ 2 * ‖Ring.inverse a‖ := mul_le_mul_of_nonneg_right hs_norm (norm_nonneg _)

/-- The Riesz spectral projection of an operator family `A` associated with the circle
`C(μ₀, r)` in `ℂ`. -/
private noncomputable def rieszProj (A : ℝ → (ℋ →L[ℂ] ℋ)) (μ₀ r : ℝ) (t : ℝ) : ℋ →L[ℂ] ℋ :=
  (2 * Real.pi * Complex.I)⁻¹ • ∮ z in C((μ₀ : ℂ), r), Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - A t)

/-- Evaluating the Riesz projection on an eigenvector of `A t` yields `v` if the eigenvalue lies
inside the circle `C(μ₀, r)` and `0` if it lies outside. -/
private lemma rieszProj_apply_eigenvector {T : ℋ →L[ℂ] ℋ} {μ₀ r : ℝ} (hr : 0 < r)
    (hunit : ∀ z ∈ Metric.sphere (μ₀ : ℂ) r, IsUnit (z • (1 : ℋ →L[ℂ] ℋ) - T))
    (hcont : ContinuousOn (fun z : ℂ => Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - T))
      (Metric.sphere (μ₀ : ℂ) r))
    {v : ℋ} (hv0 : v ≠ 0) {lam : ℝ} (hv : T v = (lam : ℂ) • v) :
    (|lam - μ₀| < r ∧
      ((2 * Real.pi * Complex.I)⁻¹ •
        ∮ z in C((μ₀ : ℂ), r), Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - T)) v = v) ∨
    (r < |lam - μ₀| ∧
      ((2 * Real.pi * Complex.I)⁻¹ •
        ∮ z in C((μ₀ : ℂ), r), Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - T)) v = 0) := by
  have : CompleteSpace ℋ := FiniteDimensional.completeSpace ℂ ℋ
  have hne_rad : |lam - μ₀| ≠ r := by
    intro heq
    have hmem : (lam : ℂ) ∈ Metric.sphere (μ₀ : ℂ) r := by
      rw [Metric.mem_sphere, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, heq]
    have hu := hunit (lam : ℂ) hmem
    have hzero : ((lam : ℂ) • (1 : ℋ →L[ℂ] ℋ) - T) v = 0 := by
      simp [sub_apply, smul_apply, one_apply_eq_self, hv]
    have h1 := congrArg (fun f : ℋ →L[ℂ] ℋ => f v) (Ring.inverse_mul_cancel _ hu)
    simp only [mul_apply_eq_comp, hzero, map_zero, one_apply_eq_self] at h1
    exact hv0 h1.symm
  have hR_v : ∀ z ∈ Metric.sphere (μ₀ : ℂ) r,
      Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - T) v = (z - (lam : ℂ))⁻¹ • v := by
    intro z hz
    have hu := hunit z hz
    have hne : z - (lam : ℂ) ≠ 0 := by
      intro h0
      have hzl : z = (lam : ℂ) := sub_eq_zero.mp h0
      rw [hzl, Metric.mem_sphere, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] at hz
      exact hne_rad hz
    have hact : (z • (1 : ℋ →L[ℂ] ℋ) - T) ((z - (lam : ℂ))⁻¹ • v) = v := by
      rw [map_smul, sub_apply, smul_apply, one_apply_eq_self, hv, ← sub_smul, smul_smul,
        inv_mul_cancel₀ hne, one_smul]
    have h1 := congrArg (fun f : ℋ →L[ℂ] ℋ => f ((z - (lam : ℂ))⁻¹ • v))
      (Ring.inverse_mul_cancel _ hu)
    simpa only [mul_apply_eq_comp, hact, one_apply_eq_self] using h1
  have happly : (∮ z in C((μ₀ : ℂ), r), Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - T)) v =
      (∮ z in C((μ₀ : ℂ), r), (z - (lam : ℂ))⁻¹) • v := by
    have hcomm : (∮ z in C((μ₀ : ℂ), r), Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - T)) v =
        ∮ z in C((μ₀ : ℂ), r), (Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - T)) v := by
      simp only [circleIntegral]
      have hcont_param : Continuous (fun θ : ℝ => deriv (circleMap (μ₀ : ℂ) r) θ •
          Ring.inverse (circleMap (μ₀ : ℂ) r θ • (1 : ℋ →L[ℂ] ℋ) - T)) := by
        have h1 : Continuous (fun θ : ℝ => deriv (circleMap (μ₀ : ℂ) r) θ) := by
          have : (fun θ : ℝ => deriv (circleMap (μ₀ : ℂ) r) θ) =
              fun θ => circleMap 0 r θ * Complex.I := by
            ext θ; exact deriv_circleMap _ _ _
          rw [this]
          exact (continuous_circleMap 0 r).mul continuous_const
        have h2 : Continuous (fun θ : ℝ =>
            Ring.inverse (circleMap (μ₀ : ℂ) r θ • (1 : ℋ →L[ℂ] ℋ) - T)) :=
          hcont.comp_continuous (continuous_circleMap (μ₀ : ℂ) r)
            (fun θ => circleMap_mem_sphere _ hr.le θ)
        exact h1.smul h2
      have h := (ContinuousLinearMap.apply ℂ ℋ v).intervalIntegral_comp_comm
        (hcont_param.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
      simpa only [ContinuousLinearMap.apply_apply, map_smul] using h.symm
    rw [hcomm]
    have hcongr : ∮ z in C((μ₀ : ℂ), r), (Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - T)) v =
        ∮ z in C((μ₀ : ℂ), r), (z - (lam : ℂ))⁻¹ • v :=
      circleIntegral.integral_congr hr.le hR_v
    rw [hcongr]
    exact circleIntegral.integral_smul_const (f := fun z : ℂ => (z - (lam : ℂ))⁻¹) v (μ₀ : ℂ) r
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rcases lt_or_gt_of_ne hne_rad with hlt | hgt
  · left
    refine ⟨hlt, ?_⟩
    rw [smul_apply, happly, smul_smul]
    have hmem_ball : (lam : ℂ) ∈ Metric.ball (μ₀ : ℂ) r := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact hlt
    rw [circleIntegral.integral_sub_inv_of_mem_ball hmem_ball, inv_mul_cancel₀ h2piI, one_smul]
  · right
    refine ⟨hgt, ?_⟩
    rw [smul_apply, happly, smul_smul]
    have hdiff : DiffContOnCl ℂ (fun z : ℂ => (z - (lam : ℂ))⁻¹) (Metric.ball (μ₀ : ℂ) r) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ hr.ne']
      intro z hz
      have hne : z - (lam : ℂ) ≠ 0 := by
        intro h0
        have hzl : z = (lam : ℂ) := sub_eq_zero.mp h0
        rw [hzl, Metric.mem_closedBall, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs] at hz
        linarith
      exact (((differentiableAt_id (x := z)).sub (differentiableAt_const (lam : ℂ))).inv
        hne).differentiableWithinAt
    rw [hdiff.circleIntegral_eq_zero hr.le, mul_zero, zero_smul]

/-- Complex-differentiability of the Riesz projection `w ↦ (2πi)⁻¹ ∮ (z - A_C w)⁻¹ dz` on a small
ball where `A_C` is holomorphic and `z - A_C w` stays uniformly invertible on `C(μ₀, r)`. -/
private lemma rieszProj_differentiableOn_complex {A_C : ℂ → (ℋ →L[ℂ] ℋ)} {w₀ : ℂ} {δ μ₀ r M : ℝ}
    (hδ : 0 < δ) (hr : 0 < r)
    (hA_diff : DifferentiableOn ℂ A_C (Metric.ball w₀ δ))
    (hunit : ∀ w ∈ Metric.ball w₀ δ, ∀ z ∈ Metric.sphere (μ₀ : ℂ) r,
      IsUnit (z • (1 : ℋ →L[ℂ] ℋ) - A_C w) ∧
      ‖Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - A_C w)‖ ≤ M) :
    DifferentiableOn ℂ
      (fun w : ℂ => (2 * Real.pi * Complex.I)⁻¹ •
        ∮ z in C((μ₀ : ℂ), r), Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - A_C w))
      (Metric.ball w₀ (δ / 2)) := by
  have : CompleteSpace ℋ := FiniteDimensional.completeSpace ℂ ℋ
  intro w hw
  have hw_in : w ∈ Metric.ball w₀ δ := Metric.ball_subset_ball (by linarith) hw
  have hρ_pos : 0 < δ / 4 := by linarith
  have hcb_sub : Metric.closedBall w (δ / 4) ⊆ Metric.ball w₀ δ := by
    intro y hy
    rw [Metric.mem_ball] at hw ⊢
    rw [Metric.mem_closedBall] at hy
    linarith [dist_triangle y w w₀]
  have hA_ana : AnalyticOnNhd ℂ A_C (Metric.ball w₀ δ) :=
    (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hA_diff
  have hderiv_cont : ContinuousOn (deriv A_C) (Metric.closedBall w (δ / 4)) :=
    (hA_ana.deriv.continuousOn).mono hcb_sub
  obtain ⟨K, hK⟩ := (isCompact_closedBall w (δ / 4)).exists_bound_of_continuousOn hderiv_cont
  have hM_nn : 0 ≤ M := by
    have hz : (μ₀ : ℂ) + r ∈ Metric.sphere (μ₀ : ℂ) r := by
      simp [abs_of_pos hr]
    exact le_trans (norm_nonneg _) (hunit w hw_in _ hz).2
  have hK_nn : 0 ≤ K :=
    le_trans (norm_nonneg _) (hK w (Metric.mem_closedBall_self hρ_pos.le))
  let F : ℂ → ℝ → (ℋ →L[ℂ] ℋ) := fun u θ =>
    deriv (circleMap (μ₀ : ℂ) r) θ •
      Ring.inverse (circleMap (μ₀ : ℂ) r θ • (1 : ℋ →L[ℂ] ℋ) - A_C u)
  let F' : ℂ → ℝ → (ℋ →L[ℂ] ℋ) := fun u θ =>
    deriv (circleMap (μ₀ : ℂ) r) θ •
      (Ring.inverse (circleMap (μ₀ : ℂ) r θ • (1 : ℋ →L[ℂ] ℋ) - A_C u) *
        deriv A_C u *
        Ring.inverse (circleMap (μ₀ : ℂ) r θ • (1 : ℋ →L[ℂ] ℋ) - A_C u))
  have hF_hasDeriv : ∀ u ∈ Metric.ball w (δ / 4), ∀ θ : ℝ,
      HasDerivAt (fun x => F x θ) (F' u θ) u := by
    intro u hu θ
    have hu_in : u ∈ Metric.ball w₀ δ := hcb_sub (Metric.ball_subset_closedBall hu)
    have hcm : circleMap (μ₀ : ℂ) r θ ∈ Metric.sphere (μ₀ : ℂ) r := circleMap_mem_sphere _ hr.le θ
    obtain ⟨hunit_u, _⟩ := hunit u hu_in _ hcm
    obtain ⟨unit_u, hunit_eq⟩ := hunit_u
    have hA_d : HasDerivAt A_C (deriv A_C u) u :=
      (hA_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hu_in)).hasDerivAt
    have hsub_d : HasDerivAt (fun x => circleMap (μ₀ : ℂ) r θ • (1 : ℋ →L[ℂ] ℋ) - A_C x)
        (-deriv A_C u) u := by
      have h := (hasDerivAt_const u (circleMap (μ₀ : ℂ) r θ • (1 : ℋ →L[ℂ] ℋ))).sub hA_d
      rw [zero_sub] at h
      exact h
    have hinv_fd : HasFDerivAt (Ring.inverse (M₀ := ℋ →L[ℂ] ℋ))
        (-(ContinuousLinearMap.mulLeftRight ℂ (ℋ →L[ℂ] ℋ) (↑unit_u⁻¹) (↑unit_u⁻¹)))
        (circleMap (μ₀ : ℂ) r θ • (1 : ℋ →L[ℂ] ℋ) - A_C u) := by
      rw [← hunit_eq]
      exact (hasStrictFDerivAt_ringInverse unit_u).hasFDerivAt
    have hcomp_d : HasDerivAt
        (fun x => Ring.inverse (circleMap (μ₀ : ℂ) r θ • (1 : ℋ →L[ℂ] ℋ) - A_C x))
        ((↑unit_u⁻¹ : ℋ →L[ℂ] ℋ) * deriv A_C u * (↑unit_u⁻¹ : ℋ →L[ℂ] ℋ)) u := by
      have hc := hinv_fd.comp_hasDerivAt u hsub_d
      have hval : (-(ContinuousLinearMap.mulLeftRight ℂ (ℋ →L[ℂ] ℋ) (↑unit_u⁻¹) (↑unit_u⁻¹)))
          (-deriv A_C u) =
          (↑unit_u⁻¹ : ℋ →L[ℂ] ℋ) * deriv A_C u * (↑unit_u⁻¹ : ℋ →L[ℂ] ℋ) := by
        simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply,
          mul_neg, neg_mul, neg_neg]
      rw [hval] at hc
      exact hc
    have hinv_eq : (↑unit_u⁻¹ : ℋ →L[ℂ] ℋ) =
        Ring.inverse (circleMap (μ₀ : ℂ) r θ • (1 : ℋ →L[ℂ] ℋ) - A_C u) := by
      rw [← hunit_eq, Ring.inverse_unit]
    rw [hinv_eq] at hcomp_d
    exact hcomp_d.const_smul (deriv (circleMap (μ₀ : ℂ) r) θ)
  have hF_cont : ∀ u ∈ Metric.ball w (δ / 4), Continuous (F u) := by
    intro u hu
    have hu_in : u ∈ Metric.ball w₀ δ := hcb_sub (Metric.ball_subset_closedBall hu)
    have h1 : Continuous (fun θ : ℝ => deriv (circleMap (μ₀ : ℂ) r) θ) := by
      have : (fun θ : ℝ => deriv (circleMap (μ₀ : ℂ) r) θ) =
          fun θ => circleMap 0 r θ * Complex.I := by
        ext θ; exact deriv_circleMap _ _ _
      rw [this]
      exact (continuous_circleMap 0 r).mul continuous_const
    have h2 : Continuous (fun θ : ℝ =>
        Ring.inverse (circleMap (μ₀ : ℂ) r θ • (1 : ℋ →L[ℂ] ℋ) - A_C u)) := by
      rw [continuous_iff_continuousAt]
      intro θ
      have hcm := circleMap_mem_sphere (μ₀ : ℂ) hr.le θ
      obtain ⟨unit_u, hunit_eq⟩ := (hunit u hu_in _ hcm).1
      have hinv_c : ContinuousAt (Ring.inverse (M₀ := ℋ →L[ℂ] ℋ)) (↑unit_u) :=
        (hasStrictFDerivAt_ringInverse (𝕜 := ℂ) (R := ℋ →L[ℂ] ℋ) unit_u).continuousAt
      rw [hunit_eq] at hinv_c
      have harg_c : ContinuousAt
          (fun t : ℝ => circleMap (μ₀ : ℂ) r t • (1 : ℋ →L[ℂ] ℋ) - A_C u) θ :=
        (((continuous_circleMap (μ₀ : ℂ) r).smul
          (continuous_const : Continuous (fun _ : ℝ => (1 : ℋ →L[ℂ] ℋ)))).sub
          (continuous_const : Continuous (fun _ : ℝ => A_C u))).continuousAt
      exact hinv_c.comp
        (f := fun t : ℝ => circleMap (μ₀ : ℂ) r t • (1 : ℋ →L[ℂ] ℋ) - A_C u) harg_c
    exact h1.smul h2
  have hF'_cont : Continuous (F' w) := by
    have hw_in' : w ∈ Metric.ball w₀ δ := hw_in
    have h1 : Continuous (fun θ : ℝ => deriv (circleMap (μ₀ : ℂ) r) θ) := by
      have : (fun θ : ℝ => deriv (circleMap (μ₀ : ℂ) r) θ) =
          fun θ => circleMap 0 r θ * Complex.I := by
        ext θ; exact deriv_circleMap _ _ _
      rw [this]
      exact (continuous_circleMap 0 r).mul continuous_const
    have h2 : Continuous (fun θ : ℝ =>
        Ring.inverse (circleMap (μ₀ : ℂ) r θ • (1 : ℋ →L[ℂ] ℋ) - A_C w)) := by
      rw [continuous_iff_continuousAt]
      intro θ
      have hcm := circleMap_mem_sphere (μ₀ : ℂ) hr.le θ
      obtain ⟨unit_u, hunit_eq⟩ := (hunit w hw_in' _ hcm).1
      have hinv_c : ContinuousAt (Ring.inverse (M₀ := ℋ →L[ℂ] ℋ)) (↑unit_u) :=
        (hasStrictFDerivAt_ringInverse (𝕜 := ℂ) (R := ℋ →L[ℂ] ℋ) unit_u).continuousAt
      rw [hunit_eq] at hinv_c
      have harg_c : ContinuousAt
          (fun t : ℝ => circleMap (μ₀ : ℂ) r t • (1 : ℋ →L[ℂ] ℋ) - A_C w) θ :=
        (((continuous_circleMap (μ₀ : ℂ) r).smul
          (continuous_const : Continuous (fun _ : ℝ => (1 : ℋ →L[ℂ] ℋ)))).sub
          (continuous_const : Continuous (fun _ : ℝ => A_C w))).continuousAt
      exact hinv_c.comp
        (f := fun t : ℝ => circleMap (μ₀ : ℂ) r t • (1 : ℋ →L[ℂ] ℋ) - A_C w) harg_c
    have hconst : Continuous (fun _ : ℝ => deriv A_C w) := continuous_const
    exact h1.smul ((h2.mul hconst).mul h2)
  have hbound : ∀ u ∈ Metric.ball w (δ / 4), ∀ θ : ℝ, ‖F' u θ‖ ≤ r * (M * K * M) := by
    intro u hu θ
    have hu_in : u ∈ Metric.ball w₀ δ := hcb_sub (Metric.ball_subset_closedBall hu)
    have hcm := circleMap_mem_sphere (μ₀ : ℂ) hr.le θ
    have hR_bd : ‖Ring.inverse (circleMap (μ₀ : ℂ) r θ • (1 : ℋ →L[ℂ] ℋ) - A_C u)‖ ≤ M :=
      (hunit u hu_in _ hcm).2
    have hA'_bd : ‖deriv A_C u‖ ≤ K := hK u (Metric.ball_subset_closedBall hu)
    have hcm_d : ‖deriv (circleMap (μ₀ : ℂ) r) θ‖ = r := by
      rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hr]
    simp only [F', norm_smul, hcm_d]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    calc ‖Ring.inverse (circleMap (μ₀ : ℂ) r θ • (1 : ℋ →L[ℂ] ℋ) - A_C u) *
            deriv A_C u *
            Ring.inverse (circleMap (μ₀ : ℂ) r θ • (1 : ℋ →L[ℂ] ℋ) - A_C u)‖
        ≤ ‖Ring.inverse (circleMap (μ₀ : ℂ) r θ • (1 : ℋ →L[ℂ] ℋ) - A_C u) * deriv A_C u‖ *
            ‖Ring.inverse (circleMap (μ₀ : ℂ) r θ • (1 : ℋ →L[ℂ] ℋ) - A_C u)‖ := norm_mul_le _ _
      _ ≤ (‖Ring.inverse (circleMap (μ₀ : ℂ) r θ • (1 : ℋ →L[ℂ] ℋ) - A_C u)‖ * ‖deriv A_C u‖) *
            ‖Ring.inverse (circleMap (μ₀ : ℂ) r θ • (1 : ℋ →L[ℂ] ℋ) - A_C u)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (M * K) * M :=
          mul_le_mul (mul_le_mul hR_bd hA'_bd (norm_nonneg _) hM_nn) hR_bd (norm_nonneg _)
            (mul_nonneg hM_nn hK_nn)
  have hderiv_int : HasDerivAt (fun u : ℂ => ∫ θ in (0 : ℝ)..2 * Real.pi, F u θ)
      (∫ θ in (0 : ℝ)..2 * Real.pi, F' w θ) w := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := fun _ => r * (M * K * M))
      (Metric.ball_mem_nhds w hρ_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Metric.ball_mem_nhds w hρ_pos] with u hu
      exact (hF_cont u hu).aestronglyMeasurable
    · exact (hF_cont w (Metric.mem_ball_self hρ_pos)).intervalIntegrable _ _
    · exact hF'_cont.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun θ _ u hu => hbound u hu θ
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun θ _ u hu => hF_hasDeriv u hu θ
  exact (hderiv_int.const_smul (2 * Real.pi * Complex.I)⁻¹).differentiableAt.differentiableWithinAt

/-- Given a real-analytic Hermitian family `A` on `(-ε₀, ε₀)` and a real eigenvalue `μ₀` of `A 0`
separated from all other eigenvalues of `A 0`, there exist `ε ∈ (0, ε₀]` and real-analytic
operator families `U, Ustar` on `(-ε, ε)` such that `U 0 = 1`, `Ustar t` is the adjoint and
two-sided inverse of `U t`, and `B t := Ustar t * A t * U t` commutes with the orthogonal
projection `P₀` onto `S := eigenspace (A 0) μ₀` (hence preserves both `S` and `Sᗮ`). -/
private lemma rieszProj_exists_intertwiner {A : ℝ → (ℋ →L[ℂ] ℋ)} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hA_ana : AnalyticOnNhd ℝ A (Set.Ioo (-ε₀) ε₀))
    (hA_sym : ∀ t ∈ Set.Ioo (-ε₀) ε₀, (A t).toLinearMap.IsSymmetric)
    (μ₀ : ℝ) :
    let S := Module.End.eigenspace (A 0).toLinearMap (μ₀ : ℂ)
    let P₀ : ℋ →L[ℂ] ℋ := S.subtypeL.comp S.orthogonalProjectionOnto
    ∃ (ε : ℝ) (U Ustar : ℝ → (ℋ →L[ℂ] ℋ)),
      0 < ε ∧ ε ≤ ε₀ ∧
      AnalyticOnNhd ℝ U (Set.Ioo (-ε) ε) ∧
      AnalyticOnNhd ℝ Ustar (Set.Ioo (-ε) ε) ∧
      U 0 = 1 ∧ Ustar 0 = 1 ∧
      (∀ t ∈ Set.Ioo (-ε) ε,
        Ustar t * U t = 1 ∧ U t * Ustar t = 1 ∧
        (∀ v w : ℋ, inner ℂ (U t v) (U t w) = inner ℂ v w) ∧
        (∀ v w : ℋ, inner ℂ (Ustar t v) w = inner ℂ v (U t w)) ∧
        (Ustar t * A t * U t) * P₀ = P₀ * (Ustar t * A t * U t)) := by
  have : CompleteSpace ℋ := FiniteDimensional.completeSpace ℂ ℋ
  intro S P₀
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε₀) ε₀ := ⟨by linarith, hε₀⟩
  have hA0_sym : (A 0).toLinearMap.IsSymmetric := hA_sym 0 h0_mem
  let b₀ := hA0_sym.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl
  let ev₀ := hA0_sym.eigenvalues (n := Module.finrank ℂ ℋ) rfl
  -- Choose `r > 0` separating `μ₀` from all other eigenvalues of `A 0`.
  obtain ⟨r, hr_pos, hr_sep⟩ :
      ∃ r : ℝ, 0 < r ∧ ∀ i : Fin (Module.finrank ℂ ℋ), ev₀ i = μ₀ ∨ 2 * r ≤ |ev₀ i - μ₀| := by
    let s : Finset (Fin (Module.finrank ℂ ℋ)) := Finset.univ.filter fun i => ev₀ i ≠ μ₀
    by_cases hs : s.Nonempty
    · let m : ℝ := s.inf' hs fun i => |ev₀ i - μ₀|
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro i hi
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hi).2)
      refine ⟨m / 2, half_pos hm_pos, fun i => ?_⟩
      by_cases hi : ev₀ i = μ₀
      · left; exact hi
      · right
        have hmem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hle : m ≤ |ev₀ i - μ₀| := Finset.inf'_le _ hmem
        linarith
    · refine ⟨1, one_pos, fun i => ?_⟩
      left
      by_contra hne
      exact hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
  have hA0_unit : ∀ z ∈ Metric.sphere (μ₀ : ℂ) r,
      IsUnit (z • (1 : ℋ →L[ℂ] ℋ) - A 0) ∧
      ‖Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - A 0)‖ ≤ 1 / r := by
    intro z hz
    refine isUnit_sub_symmetric hA0_sym hr_pos fun i => ?_
    have hz_dist : ‖z - (μ₀ : ℂ)‖ = r := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
    change r ≤ ‖z - (ev₀ i : ℂ)‖
    rcases hr_sep i with heq | hge
    · rw [heq, hz_dist]
    · have htri : ‖(ev₀ i : ℂ) - (μ₀ : ℂ)‖ ≤ ‖(ev₀ i : ℂ) - z‖ + ‖z - (μ₀ : ℂ)‖ := by
        have := norm_add_le ((ev₀ i : ℂ) - z) (z - (μ₀ : ℂ))
        simpa using this
      have hdiff : ‖(ev₀ i : ℂ) - (μ₀ : ℂ)‖ = |ev₀ i - μ₀| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hrev : ‖(ev₀ i : ℂ) - z‖ = ‖z - (ev₀ i : ℂ)‖ := norm_sub_rev _ _
      rw [hdiff, hz_dist, hrev] at htri
      linarith
  -- Shrink to `(-ε₁, ε₁)` where `‖A t - A 0‖ ≤ r / 2`.
  have hA_cont0 : ContinuousAt A 0 := (hA_ana 0 h0_mem).continuousAt
  obtain ⟨ε₁, hε₁_pos, hε₁_le, hA_close⟩ :
      ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ ε₀ ∧ ∀ t ∈ Set.Ioo (-ε₁) ε₁, ‖A t - A 0‖ ≤ r / 2 := by
    rw [Metric.continuousAt_iff] at hA_cont0
    obtain ⟨δ, hδ_pos, hδ⟩ := hA_cont0 (r / 2) (half_pos hr_pos)
    refine ⟨min δ ε₀, lt_min hδ_pos hε₀, min_le_right _ _, fun t ht => ?_⟩
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le (abs_lt.mpr ht) (min_le_left _ _)
    have := hδ hdist
    rw [dist_eq_norm] at this
    exact this.le
  have hAt_unit : ∀ t ∈ Set.Ioo (-ε₁) ε₁, ∀ z ∈ Metric.sphere (μ₀ : ℂ) r,
      IsUnit (z • (1 : ℋ →L[ℂ] ℋ) - A t) ∧
      ‖Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - A t)‖ ≤ 2 / r := by
    intro t ht z hz
    obtain ⟨hu0, hbd0⟩ := hA0_unit z hz
    have hsmall : ‖A t - A 0‖ * ‖Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - A 0)‖ ≤ 1 / 2 := by
      calc ‖A t - A 0‖ * ‖Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - A 0)‖
          ≤ (r / 2) * (1 / r) :=
            mul_le_mul (hA_close t ht) hbd0 (norm_nonneg _) (half_pos hr_pos).le
        _ = 1 / 2 := by field_simp
    have hsub : z • (1 : ℋ →L[ℂ] ℋ) - A t = (z • (1 : ℋ →L[ℂ] ℋ) - A 0) - (A t - A 0) := by abel
    rw [hsub]
    obtain ⟨hut, hbdt⟩ := isUnit_sub_of_norm_mul_le_half hu0 hsmall
    refine ⟨hut, le_trans hbdt ?_⟩
    calc 2 * ‖Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - A 0)‖
        ≤ 2 * (1 / r) := mul_le_mul_of_nonneg_left hbd0 (by norm_num)
      _ = 2 / r := by ring
  let P : ℝ → (ℋ →L[ℂ] ℋ) := rieszProj A μ₀ r
  -- Real-analyticity of `P` on `(-ε₁, ε₁)` via complexification.
  have hP_ana : AnalyticOnNhd ℝ P (Set.Ioo (-ε₁) ε₁) := by
    intro t₀ ht₀
    have ht₀_0 : t₀ ∈ Set.Ioo (-ε₀) ε₀ := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    obtain ⟨δ, A_C, hδ_pos, hAC_diff, hAC_eq⟩ :=
      exists_complex_extension_of_analyticAt (hA_ana t₀ ht₀_0)
    have hAC_cont : ContinuousAt A_C (t₀ : ℂ) :=
      (hAC_diff.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))).continuousAt
    rw [Metric.continuousAt_iff] at hAC_cont
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hAC_cont (r / 4) (by positivity)
    let δ' : ℝ := min δ δ₁
    have hδ'_pos : 0 < δ' := lt_min hδ_pos hδ₁_pos
    have hAC_unit : ∀ w ∈ Metric.ball (t₀ : ℂ) δ', ∀ z ∈ Metric.sphere (μ₀ : ℂ) r,
        IsUnit (z • (1 : ℋ →L[ℂ] ℋ) - A_C w) ∧
        ‖Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - A_C w)‖ ≤ 4 / r := by
      intro w hw z hz
      obtain ⟨hut0, hbdt0⟩ := hAt_unit t₀ ht₀ z hz
      have hw_δ₁ : dist w (t₀ : ℂ) < δ₁ := lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _)
      have hAw_close : ‖A_C w - A t₀‖ ≤ r / 4 := by
        have h := hδ₁ hw_δ₁
        rw [hAC_eq t₀ (by rw [sub_self, abs_zero]; exact hδ_pos), dist_eq_norm] at h
        exact h.le
      have hsmall : ‖A_C w - A t₀‖ * ‖Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - A t₀)‖ ≤ 1 / 2 := by
        calc ‖A_C w - A t₀‖ * ‖Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - A t₀)‖
            ≤ (r / 4) * (2 / r) :=
              mul_le_mul hAw_close hbdt0 (norm_nonneg _) (by positivity)
          _ = 1 / 2 := by field_simp; norm_num
      have hsub : z • (1 : ℋ →L[ℂ] ℋ) - A_C w =
          (z • (1 : ℋ →L[ℂ] ℋ) - A t₀) - (A_C w - A t₀) := by abel
      rw [hsub]
      obtain ⟨huw, hbdw⟩ := isUnit_sub_of_norm_mul_le_half hut0 hsmall
      refine ⟨huw, le_trans hbdw ?_⟩
      calc 2 * ‖Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - A t₀)‖
          ≤ 2 * (2 / r) := mul_le_mul_of_nonneg_left hbdt0 (by norm_num)
        _ = 4 / r := by ring
    have hPC_diff := rieszProj_differentiableOn_complex hδ'_pos hr_pos
      (hAC_diff.mono (Metric.ball_subset_ball (min_le_left _ _))) hAC_unit
    have hP_real := analyticAt_real_of_complex_differentiableOn (half_pos hδ'_pos) hPC_diff
    refine hP_real.congr ?_
    filter_upwards [Metric.ball_mem_nhds t₀ (half_pos hδ'_pos)] with t ht
    have ht_δ : |t - t₀| < δ := by
      have h1 : |t - t₀| < δ' / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have h2 : δ' / 2 < δ := lt_of_lt_of_le (half_lt_self hδ'_pos) (min_le_left _ _)
      linarith
    simp only [P, rieszProj, hAC_eq t ht_δ]
  -- Algebraic properties of `P t` for every `t ∈ (-ε₁, ε₁)` via the eigenbasis of `A t`.
  have hP_alg : ∀ t ∈ Set.Ioo (-ε₁) ε₁,
      P t * P t = P t ∧ (P t).toLinearMap.IsSymmetric ∧ P t * A t = A t * P t := by
    intro t ht
    have ht0 : t ∈ Set.Ioo (-ε₀) ε₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsym := hA_sym t ht0
    let bt := hsym.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl
    let evt := hsym.eigenvalues (n := Module.finrank ℂ ℋ) rfl
    have hcont_inv : ContinuousOn (fun z : ℂ => Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - A t))
        (Metric.sphere (μ₀ : ℂ) r) := by
      intro z hz
      obtain ⟨unit_z, hunit_eq⟩ := (hAt_unit t ht z hz).1
      have hinv_c : ContinuousAt (Ring.inverse (M₀ := ℋ →L[ℂ] ℋ)) (↑unit_z) :=
        (hasStrictFDerivAt_ringInverse (𝕜 := ℂ) (R := ℋ →L[ℂ] ℋ) unit_z).continuousAt
      rw [hunit_eq] at hinv_c
      have harg_c : ContinuousAt (fun w : ℂ => w • (1 : ℋ →L[ℂ] ℋ) - A t) z :=
        ((continuous_id.smul (continuous_const : Continuous (fun _ : ℂ => (1 : ℋ →L[ℂ] ℋ)))).sub
          (continuous_const : Continuous (fun _ : ℂ => A t))).continuousAt
      exact (hinv_c.comp (f := fun w : ℂ => w • (1 : ℋ →L[ℂ] ℋ) - A t) harg_c).continuousWithinAt
    have hP_bt : ∀ i, P t (bt i) = bt i ∨ P t (bt i) = 0 := by
      intro i
      have hne : bt i ≠ 0 := by
        intro h0; have := bt.orthonormal.1 i; rw [h0, norm_zero] at this; norm_num at this
      rcases rieszProj_apply_eigenvector hr_pos (fun z hz => (hAt_unit t ht z hz).1) hcont_inv
          hne (hsym.apply_eigenvectorBasis rfl i) with ⟨_, h1⟩ | ⟨_, h0⟩
      · left; exact h1
      · right; exact h0
    refine ⟨?_, ?_, ?_⟩
    · ext v
      rw [← bt.sum_repr' v]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rcases hP_bt i with h1 | h0
      · simp [mul_apply_eq_comp, h1]
      · simp [mul_apply_eq_comp, h0]
    · intro u v
      rw [← bt.sum_repr' u, ← bt.sum_repr' v]
      simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        ContinuousLinearMap.coe_coe]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : j = i
      · subst hij
        rcases hP_bt j with h1 | h0
        · simp [h1]
        · simp [h0]
      · rcases hP_bt j with h | h <;> rcases hP_bt i with h' | h' <;>
          simp [h, h', bt.orthonormal.2 hij]
    · ext v
      rw [← bt.sum_repr' v]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hAt_bi : A t (bt i) = (evt i : ℂ) • bt i := hsym.apply_eigenvectorBasis rfl i
      rcases hP_bt i with h1 | h0
      · simp [mul_apply_eq_comp, hAt_bi, h1]
      · simp [mul_apply_eq_comp, hAt_bi, h0]
  -- Identify `P 0 = P₀` (the orthogonal projection onto `S = eigenspace (A 0) μ₀`).
  have hP0_eq : P 0 = P₀ := by
    have h0_in1 : (0 : ℝ) ∈ Set.Ioo (-ε₁) ε₁ := ⟨by linarith, hε₁_pos⟩
    have hcont_inv0 : ContinuousOn (fun z : ℂ => Ring.inverse (z • (1 : ℋ →L[ℂ] ℋ) - A 0))
        (Metric.sphere (μ₀ : ℂ) r) := by
      intro z hz
      obtain ⟨unit_z, hunit_eq⟩ := (hA0_unit z hz).1
      have hinv_c : ContinuousAt (Ring.inverse (M₀ := ℋ →L[ℂ] ℋ)) (↑unit_z) :=
        (hasStrictFDerivAt_ringInverse (𝕜 := ℂ) (R := ℋ →L[ℂ] ℋ) unit_z).continuousAt
      rw [hunit_eq] at hinv_c
      have harg_c : ContinuousAt (fun w : ℂ => w • (1 : ℋ →L[ℂ] ℋ) - A 0) z :=
        ((continuous_id.smul (continuous_const : Continuous (fun _ : ℂ => (1 : ℋ →L[ℂ] ℋ)))).sub
          (continuous_const : Continuous (fun _ : ℂ => A 0))).continuousAt
      exact (hinv_c.comp (f := fun w : ℂ => w • (1 : ℋ →L[ℂ] ℋ) - A 0) harg_c).continuousWithinAt
    ext v
    rw [← b₀.sum_repr' v]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hne : b₀ i ≠ 0 := by
      intro h0; have := b₀.orthonormal.1 i; rw [h0, norm_zero] at this; norm_num at this
    have hA0_bi : A 0 (b₀ i) = (ev₀ i : ℂ) • b₀ i := hA0_sym.apply_eigenvectorBasis rfl i
    rcases hr_sep i with heq | hge
    · have hmemS : b₀ i ∈ S := by
        rw [Module.End.mem_eigenspace_iff]
        simpa [heq] using hA0_bi
      have hP0_bi : P₀ (b₀ i) = b₀ i := by
        simp [P₀, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨b₀ i, hmemS⟩]
      rw [hP0_bi]
      rcases rieszProj_apply_eigenvector hr_pos (fun z hz => (hA0_unit z hz).1) hcont_inv0
          hne hA0_bi with ⟨_, h1⟩ | ⟨hgt, _⟩
      · exact h1
      · rw [heq, sub_self, abs_zero] at hgt; linarith
    · have horth : b₀ i ∈ Sᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        rw [Module.End.mem_eigenspace_iff] at hu
        have h1 : (μ₀ : ℂ) * inner ℂ u (b₀ i) = (ev₀ i : ℂ) * inner ℂ u (b₀ i) := by
          have hsym_eq : inner ℂ (A 0 u) (b₀ i) = inner ℂ u (A 0 (b₀ i)) := hA0_sym u (b₀ i)
          have hu' : A 0 u = (μ₀ : ℂ) • u := hu
          rw [hu', hA0_bi, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym_eq
          exact hsym_eq
        have hne_ev : (μ₀ : ℂ) - (ev₀ i : ℂ) ≠ 0 := by
          intro h0
          have : ev₀ i = μ₀ := by exact_mod_cast (sub_eq_zero.mp h0).symm
          rw [this, sub_self, abs_zero] at hge; linarith
        have : ((μ₀ : ℂ) - (ev₀ i : ℂ)) * inner ℂ u (b₀ i) = 0 := by linear_combination h1
        exact (mul_eq_zero.mp this).resolve_left hne_ev
      have hP0_bi : P₀ (b₀ i) = 0 := by
        simp [P₀, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal horth]
      rw [hP0_bi]
      rcases rieszProj_apply_eigenvector hr_pos (fun z hz => (hA0_unit z hz).1) hcont_inv0
          hne hA0_bi with ⟨hlt, _⟩ | ⟨_, h0⟩
      · linarith
      · exact h0
  -- Shrink to `(-ε₂, ε₂)` where `‖P t - P 0‖ < 1`.
  have hP_cont0 : ContinuousAt P 0 := (hP_ana 0 ⟨by linarith, hε₁_pos⟩).continuousAt
  obtain ⟨ε₂, hε₂_pos, hε₂_le1, hP_close⟩ :
      ∃ ε₂ : ℝ, 0 < ε₂ ∧ ε₂ ≤ ε₁ ∧ ∀ t ∈ Set.Ioo (-ε₂) ε₂, ‖P t - P 0‖ < 1 := by
    rw [Metric.continuousAt_iff] at hP_cont0
    obtain ⟨δ, hδ_pos, hδ⟩ := hP_cont0 1 zero_lt_one
    refine ⟨min δ ε₁, lt_min hδ_pos hε₁_pos, min_le_right _ _, fun t ht => ?_⟩
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le (abs_lt.mpr ht) (min_le_left _ _)
    simpa [dist_eq_norm] using hδ hdist
  -- Build Kato's unitary intertwiner `U(t)` and its adjoint `Ustar(t)`.
  let X : ℝ → (ℋ →L[ℂ] ℋ) := fun t => (P t - P 0) ^ 2
  let Q : ℝ → (ℋ →L[ℂ] ℋ) := fun t => P t * P 0 + (1 - P t) * (1 - P 0)
  let Qstar : ℝ → (ℋ →L[ℂ] ℋ) := fun t => P 0 * P t + (1 - P 0) * (1 - P t)
  let U : ℝ → (ℋ →L[ℂ] ℋ) := fun t => invSqrtOneSub (X t) * Q t
  let Ustar : ℝ → (ℋ →L[ℂ] ℋ) := fun t => Qstar t * invSqrtOneSub (X t)
  have hP_ana2 : AnalyticOnNhd ℝ P (Set.Ioo (-ε₂) ε₂) :=
    hP_ana.mono (Set.Ioo_subset_Ioo (by linarith) hε₂_le1)
  have hX_ana : AnalyticOnNhd ℝ X (Set.Ioo (-ε₂) ε₂) :=
    (hP_ana2.sub analyticOnNhd_const).pow 2
  have hQ_ana : AnalyticOnNhd ℝ Q (Set.Ioo (-ε₂) ε₂) :=
    (hP_ana2.mul analyticOnNhd_const).add
      ((analyticOnNhd_const.sub hP_ana2).mul analyticOnNhd_const)
  have hQstar_ana : AnalyticOnNhd ℝ Qstar (Set.Ioo (-ε₂) ε₂) :=
    (analyticOnNhd_const.mul hP_ana2).add
      (analyticOnNhd_const.mul (analyticOnNhd_const.sub hP_ana2))
  have hX_norm : ∀ t ∈ Set.Ioo (-ε₂) ε₂, ‖X t‖ < 1 := by
    intro t ht
    have h1 := hP_close t ht
    calc ‖(P t - P 0) ^ 2‖ ≤ ‖P t - P 0‖ ^ 2 := opNorm_pow_le _ 2
      _ < 1 ^ 2 := by nlinarith [norm_nonneg (P t - P 0)]
      _ = 1 := one_pow 2
  have hS_ana : AnalyticOnNhd ℝ (fun t => invSqrtOneSub (X t)) (Set.Ioo (-ε₂) ε₂) :=
    fun t ht => (analyticAt_invSqrtOneSub_real (hX_norm t ht)).comp (hX_ana t ht)
  have hU_ana : AnalyticOnNhd ℝ U (Set.Ioo (-ε₂) ε₂) := hS_ana.mul hQ_ana
  have hUstar_ana : AnalyticOnNhd ℝ Ustar (Set.Ioo (-ε₂) ε₂) := hQstar_ana.mul hS_ana
  have hP0_idem : P 0 * P 0 = P 0 := (hP_alg 0 ⟨by linarith, hε₁_pos⟩).1
  have hP0_sym : (P 0).toLinearMap.IsSymmetric := (hP_alg 0 ⟨by linarith, hε₁_pos⟩).2.1
  have hU0 : U 0 = 1 := by
    simp only [U, X, Q, sub_self, zero_pow (by norm_num : 2 ≠ 0), invSqrtOneSub_zero, one_mul,
      sub_mul, mul_sub, one_mul, mul_one, hP0_idem]
    abel
  have hUstar0 : Ustar 0 = 1 := by
    simp only [Ustar, X, Qstar, sub_self, zero_pow (by norm_num : 2 ≠ 0), invSqrtOneSub_zero,
      mul_one, sub_mul, mul_sub, one_mul, hP0_idem]
    abel
  refine ⟨ε₂, U, Ustar, hε₂_pos, le_trans hε₂_le1 hε₁_le, hU_ana, hUstar_ana, hU0, hUstar0, ?_⟩
  intro t ht
  have ht1 : t ∈ Set.Ioo (-ε₁) ε₁ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hPt_idem, hPt_sym, hPt_comm⟩ := hP_alg t ht1
  have hXt_sym : (X t).toLinearMap.IsSymmetric := by
    intro u v
    have hdiff_sym : ∀ a b : ℋ,
        inner ℂ ((P t - P 0) a) b = inner ℂ a ((P t - P 0) b) := fun a b => by
      simp only [sub_apply, inner_sub_left, inner_sub_right]
      exact congrArg₂ (· - ·) (hPt_sym a b) (hP0_sym a b)
    have hsq : X t = (P t - P 0) * (P t - P 0) := sq (P t - P 0)
    change inner ℂ (X t u) v = inner ℂ u (X t v)
    rw [hsq, mul_apply_eq_comp, mul_apply_eq_comp, hdiff_sym, hdiff_sym]
  obtain ⟨hSt_sym, hSt_sq⟩ := invSqrtOneSub_isSymmetric_and_sq_mul hXt_sym (hX_norm t ht)
  -- Commutation of `X t` with `P t`, `P 0`, `Qstar t`.
  have hPt2 : ∀ Y : ℋ →L[ℂ] ℋ, P t * (P t * Y) = P t * Y := fun Y => by
    rw [← mul_assoc, hPt_idem]
  have hP02 : ∀ Y : ℋ →L[ℂ] ℋ, P 0 * (P 0 * Y) = P 0 * Y := fun Y => by
    rw [← mul_assoc, hP0_idem]
  have hX_expand : X t = P t - P t * P 0 - P 0 * P t + P 0 := by
    simp only [X, sq, sub_mul, mul_sub, hPt_idem, hP0_idem]
    abel
  have hX_comm_Pt : X t * P t = P t * X t := by
    rw [hX_expand]
    simp only [add_mul, sub_mul, mul_add, mul_sub, mul_assoc, hPt2, hPt_idem]
    abel
  have hX_comm_P0 : X t * P 0 = P 0 * X t := by
    rw [hX_expand]
    simp only [add_mul, sub_mul, mul_add, mul_sub, mul_assoc, hP02, hP0_idem]
    abel
  have hS_comm_Pt : invSqrtOneSub (X t) * P t = P t * invSqrtOneSub (X t) :=
    invSqrtOneSub_commute (hX_norm t ht) hX_comm_Pt
  have hQstar_Q : Qstar t * Q t = 1 - X t := by
    rw [hX_expand]
    simp only [Qstar, Q, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc,
      hPt2, hPt_idem, hP0_idem]
    abel
  have hQ_Qstar : Q t * Qstar t = 1 - X t := by
    rw [hX_expand]
    simp only [Qstar, Q, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc,
      hP02, hPt_idem, hP0_idem]
    abel
  have hPt_Q : P t * Q t = Q t * P 0 := by
    simp only [Q, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc,
      hPt2, hPt_idem, hP0_idem]
    abel
  have hUstar_U : Ustar t * U t = 1 := by
    calc Ustar t * U t
        = Qstar t * (invSqrtOneSub (X t) * invSqrtOneSub (X t)) * Q t := by
          simp only [Ustar, U, mul_assoc]
      _ = (invSqrtOneSub (X t) * invSqrtOneSub (X t)) * (Qstar t * Q t) := by
          have hS_comm_Qstar : invSqrtOneSub (X t) * Qstar t = Qstar t * invSqrtOneSub (X t) := by
            refine invSqrtOneSub_commute (hX_norm t ht) ?_
            have h1 : X t * (P 0 * P t) = (P 0 * P t) * X t := by
              rw [← mul_assoc, hX_comm_P0, mul_assoc, hX_comm_Pt, ← mul_assoc]
            simp only [Qstar, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one,
              h1, hX_comm_P0, hX_comm_Pt]
          rw [← mul_assoc (Qstar t), ← hS_comm_Qstar, mul_assoc _ (Qstar t),
            ← hS_comm_Qstar]
          simp only [mul_assoc]
      _ = 1 := by rw [hQstar_Q, hSt_sq]
  have hU_Ustar : U t * Ustar t = 1 := by
    calc U t * Ustar t
        = invSqrtOneSub (X t) * (Q t * Qstar t) * invSqrtOneSub (X t) := by
          simp only [U, Ustar, mul_assoc]
      _ = invSqrtOneSub (X t) * invSqrtOneSub (X t) * (Q t * Qstar t) := by
          rw [hQ_Qstar]
          have hcomm1X : (1 - X t) * invSqrtOneSub (X t) = invSqrtOneSub (X t) * (1 - X t) := by
            rw [sub_mul, one_mul, mul_sub, mul_one, invSqrtOneSub_commute (hX_norm t ht) rfl]
          rw [mul_assoc (invSqrtOneSub (X t)), hcomm1X, ← mul_assoc]
      _ = 1 := by rw [hQ_Qstar, hSt_sq]
  have hUstar_adj : ∀ v w : ℋ, inner ℂ (Ustar t v) w = inner ℂ v (U t w) := by
    intro v w
    have hP0_s : ∀ a b : ℋ, inner ℂ (P 0 a) b = inner ℂ a (P 0 b) := hP0_sym
    have hPt_s : ∀ a b : ℋ, inner ℂ (P t a) b = inner ℂ a (P t b) := hPt_sym
    have hS_s : ∀ a b : ℋ, inner ℂ (invSqrtOneSub (X t) a) b = inner ℂ a (invSqrtOneSub (X t) b) :=
      hSt_sym
    have hQ_adj : ∀ a b : ℋ, inner ℂ (Qstar t a) b = inner ℂ a (Q t b) := by
      intro a b
      simp only [Qstar, Q, add_apply, sub_apply,
        mul_apply_eq_comp, one_apply_eq_self, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right]
      rw [hP0_s (P t a) b, hPt_s a (P 0 b), hP0_s (a - P t a) b,
        inner_sub_left, hPt_s a b, hPt_s a (P 0 b)]
      simp only [map_sub, inner_sub_right]
      ring
    simp only [Ustar, U, mul_apply_eq_comp]
    rw [hQ_adj, hS_s]
  have hU_isom : ∀ v w : ℋ, inner ℂ (U t v) (U t w) = inner ℂ v w := by
    intro v w
    rw [← hUstar_adj]
    have h1 : Ustar t (U t v) = v := by
      simpa [mul_apply_eq_comp] using congrArg (fun f : ℋ →L[ℂ] ℋ => f v) hUstar_U
    rw [h1]
  have hPt_U : P t * U t = U t * P 0 := by
    simp only [U]
    rw [← mul_assoc, ← hS_comm_Pt, mul_assoc, hPt_Q, mul_assoc]
  have hcomm_B : (Ustar t * A t * U t) * P₀ = P₀ * (Ustar t * A t * U t) := by
    rw [← hP0_eq]
    calc (Ustar t * A t * U t) * P 0
        = Ustar t * A t * (U t * P 0) := by simp only [mul_assoc]
      _ = Ustar t * A t * (P t * U t) := by rw [← hPt_U]
      _ = Ustar t * (A t * P t) * U t := by simp only [mul_assoc]
      _ = Ustar t * (P t * A t) * U t := by rw [hPt_comm]
      _ = (Ustar t * P t) * A t * U t := by simp only [mul_assoc]
      _ = (P 0 * Ustar t) * A t * U t := by
          have h1 : Ustar t * P t = P 0 * Ustar t := by
            calc Ustar t * P t = Ustar t * P t * (U t * Ustar t) := by rw [hU_Ustar, mul_one]
              _ = Ustar t * (P t * U t) * Ustar t := by simp only [mul_assoc]
              _ = Ustar t * (U t * P 0) * Ustar t := by rw [hPt_U]
              _ = (Ustar t * U t) * P 0 * Ustar t := by simp only [mul_assoc]
              _ = P 0 * Ustar t := by rw [hUstar_U, one_mul]
          rw [h1]
      _ = P 0 * (Ustar t * A t * U t) := by simp only [mul_assoc]
  exact ⟨hUstar_U, hU_Ustar, hU_isom, hUstar_adj, hcomm_B⟩

end RieszKato

section Rellich

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [FiniteDimensional ℂ ℋ]

/-- Helper: real-analyticity of `t ↦ L (A t)` for any continuous `ℝ`-linear map `L`. -/
private lemma analyticOnNhd_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set ℝ} {f : ℝ → E}
    (hf : AnalyticOnNhd ℝ f s) (L : E →L[ℝ] F) :
    AnalyticOnNhd ℝ (fun t => L (f t)) s :=
  fun t ht => (L.analyticAt (f t)).comp (hf t ht)

/-- Helper: real-analyticity of `t ↦ A t (v t)` for real-analytic `A : ℝ → (E →L[ℂ] F)` and
`v : ℝ → E`. -/
private lemma analyticOnNhd_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F] {s : Set ℝ}
    {A : ℝ → (E →L[ℂ] F)} {v : ℝ → E}
    (hA : AnalyticOnNhd ℝ A s) (hv : AnalyticOnNhd ℝ v s) :
    AnalyticOnNhd ℝ (fun t => A t (v t)) s := by
  intro t₀ ht₀
  obtain ⟨δ₁, A_C, hδ₁, hAC_diff, hAC_eq⟩ := exists_complex_extension_of_analyticAt (hA t₀ ht₀)
  obtain ⟨δ₂, v_C, hδ₂, hvC_diff, hvC_eq⟩ := exists_complex_extension_of_analyticAt (hv t₀ ht₀)
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hdiff : DifferentiableOn ℂ (fun w => A_C w (v_C w)) (Metric.ball (t₀ : ℂ) δ) := fun w hw =>
    (hAC_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
      (Metric.ball_subset_ball (min_le_left _ _) hw))).clm_apply
      (hvC_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (min_le_right _ _) hw))) |>.differentiableWithinAt
  refine (analyticAt_real_of_complex_differentiableOn hδ hdiff).congr ?_
  filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
  have hlt : |t - t₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  rw [hAC_eq t (lt_of_lt_of_le hlt (min_le_left _ _)),
    hvC_eq t (lt_of_lt_of_le hlt (min_le_right _ _))]

/-- Helper: real-analyticity of `t ↦ c t • T` for real-analytic `c : ℝ → ℝ` and fixed `T`. -/
private lemma analyticOnNhd_real_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} {c : ℝ → ℝ} (hc : AnalyticOnNhd ℝ c s) (T : E) :
    AnalyticOnNhd ℝ (fun t => c t • T) s := by
  let smL : ℝ →L[ℝ] E :=
    LinearMap.mkContinuous
      { toFun := fun (r : ℝ) => r • T
        map_add' := fun r₁ r₂ => add_smul r₁ r₂ T
        map_smul' := fun r₁ r₂ => by simp [mul_smul] }
      ‖T‖ fun r => by simp [norm_smul, mul_comm]
  intro t ht
  exact (smL.analyticAt (c t)).comp (hc t ht)

/-- Helper: real-analyticity of `t ↦ (L (A t)).re` for a complex continuous linear map `L`. -/
private lemma analyticOnNhd_re_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Set ℝ} {A : ℝ → E} (hA : AnalyticOnNhd ℝ A s) (L : E →L[ℂ] ℂ) :
    AnalyticOnNhd ℝ (fun t => (L (A t)).re) s := by
  let Lr : E →L[ℝ] ℝ := Complex.reCLM.comp (L.restrictScalars ℝ)
  intro t ht
  exact (Lr.analyticAt (A t)).comp (hA t ht)

/-- Helper: real-analyticity of `t ↦ π.comp ((B t).comp ι)` for fixed `π, ι`. -/
private lemma analyticOnNhd_sandwich {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {s : Set ℝ} {B : ℝ → (E →L[ℂ] E)}
    (hB : AnalyticOnNhd ℝ B s) (π : E →L[ℂ] F) (ι : F →L[ℂ] E) :
    AnalyticOnNhd ℝ (fun t => π.comp ((B t).comp ι)) s := by
  let L : (E →L[ℂ] E) →L[ℝ] (F →L[ℂ] F) :=
    LinearMap.mkContinuous
      { toFun := fun (T : E →L[ℂ] E) => π.comp (T.comp ι)
        map_add' := fun T₁ T₂ => by ext u; simp
        map_smul' := fun r T => by ext u; simp }
      (‖π‖ * ‖ι‖) fun T => by
        calc ‖π.comp (T.comp ι)‖
            ≤ ‖π‖ * ‖T.comp ι‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖π‖ * (‖T‖ * ‖ι‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
          _ = ‖π‖ * ‖ι‖ * ‖T‖ := by ring
  intro t ht
  exact (L.analyticAt (B t)).comp (hB t ht)

/-- Isometric linear equivalence between a submodule `S` of `M` and `S.map M.subtype` in `ℋ`. -/
private noncomputable def submoduleMapEquiv (M : Submodule ℂ ℋ) (S : Submodule ℂ M) :
    S ≃ₗᵢ[ℂ] (S.map M.subtype) where
  toFun u := ⟨((u : M) : ℋ), Submodule.mem_map_of_mem u.2⟩
  invFun v :=
    let hM : (v : ℋ) ∈ M := by
      rcases Submodule.mem_map.mp v.2 with ⟨x, _, hx⟩
      exact hx ▸ x.2
    ⟨⟨(v : ℋ), hM⟩, by
      rcases Submodule.mem_map.mp v.2 with ⟨x, hxS, hx⟩
      have hEq : (⟨(v : ℋ), hM⟩ : M) = x := Subtype.ext hx.symm
      exact hEq ▸ hxS⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := by ext; rfl
  right_inv v := by ext; rfl
  norm_map' _ := rfl

/-- **Rellich's Theorem (Kato Ch. II §6.2)**: Every real-analytic family of Hermitian operators on
a finite-dimensional complex inner-product subspace `M ⊆ ℋ` admits real-analytic eigenvalue
branches and orthonormal real-analytic eigenvector branches on a neighborhood of `0`. -/
private lemma rellich_analytic_diagonalization_subspace (n : ℕ) :
    ∀ (M : Submodule ℂ ℋ) (_ : Module.finrank ℂ M = n)
      (A : ℝ → (M →L[ℂ] M)) (ε₀ : ℝ) (_ : 0 < ε₀)
      (_ : AnalyticOnNhd ℝ A (Set.Ioo (-ε₀) ε₀))
      (_ : ∀ t ∈ Set.Ioo (-ε₀) ε₀, (A t).toLinearMap.IsSymmetric),
      ∃ (ε : ℝ) (lam : Fin n → ℝ → ℝ) (ψ : Fin n → ℝ → M),
        0 < ε ∧ ε ≤ ε₀ ∧
        (∀ i : Fin n, AnalyticOnNhd ℝ (lam i) (Set.Ioo (-ε) ε) ∧
          AnalyticOnNhd ℝ (ψ i) (Set.Ioo (-ε) ε)) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, Orthonormal ℂ (fun i : Fin n => ψ i t) ∧
          ∀ i : Fin n, A t (ψ i t) = (lam i t : ℂ) • ψ i t) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hdim A ε₀ hε₀ hA_ana hA_sym
    have : CompleteSpace M := FiniteDimensional.completeSpace ℂ M
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨ε₀, Fin.elim0, Fin.elim0, hε₀, le_rfl, fun i => i.elim0, fun _ _ =>
        ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩⟩
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    -- Helper: split any real-analytic Hermitian family `F` on `M` whose value `F 0` has at least
    -- two distinct eigenvalues, using `rieszProj_exists_intertwiner` + strong induction.
    have hsplit : ∀ (F : ℝ → (M →L[ℂ] M)) (δ₀ : ℝ) (_ : 0 < δ₀)
        (_ : AnalyticOnNhd ℝ F (Set.Ioo (-δ₀) δ₀))
        (_ : ∀ t ∈ Set.Ioo (-δ₀) δ₀, (F t).toLinearMap.IsSymmetric)
        (μ₀ : ℝ) (_ : 0 < Module.finrank ℂ (Module.End.eigenspace (F 0).toLinearMap (μ₀ : ℂ)))
        (_ : Module.finrank ℂ (Module.End.eigenspace (F 0).toLinearMap (μ₀ : ℂ)) < n),
        ∃ (ε : ℝ) (lam : Fin n → ℝ → ℝ) (ψ : Fin n → ℝ → M),
          0 < ε ∧ ε ≤ δ₀ ∧
          (∀ i : Fin n, AnalyticOnNhd ℝ (lam i) (Set.Ioo (-ε) ε) ∧
            AnalyticOnNhd ℝ (ψ i) (Set.Ioo (-ε) ε)) ∧
          (∀ t ∈ Set.Ioo (-ε) ε, Orthonormal ℂ (fun i : Fin n => ψ i t) ∧
            ∀ i : Fin n, F t (ψ i t) = (lam i t : ℂ) • ψ i t) := by
      intro F δ₀ hδ₀ hF_ana hF_sym μ₀ hS_pos hS_lt
      let S : Submodule ℂ M := Module.End.eigenspace (F 0).toLinearMap (μ₀ : ℂ)
      let P₀ : M →L[ℂ] M := S.subtypeL.comp S.orthogonalProjectionOnto
      obtain ⟨ε₁, U, Ustar, hε₁_pos, hε₁_le, hU_ana, hUstar_ana, _, _, hU_props⟩ :=
        rieszProj_exists_intertwiner hδ₀ hF_ana hF_sym μ₀
      let B : ℝ → (M →L[ℂ] M) := fun t => Ustar t * F t * U t
      have hF_ana1 : AnalyticOnNhd ℝ F (Set.Ioo (-ε₁) ε₁) :=
        hF_ana.mono (Set.Ioo_subset_Ioo (by linarith) hε₁_le)
      have hB_ana : AnalyticOnNhd ℝ B (Set.Ioo (-ε₁) ε₁) := (hUstar_ana.mul hF_ana1).mul hU_ana
      have hB_sym : ∀ t ∈ Set.Ioo (-ε₁) ε₁, (B t).toLinearMap.IsSymmetric := by
        intro t ht u v
        have ht0 : t ∈ Set.Ioo (-δ₀) δ₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        obtain ⟨_, _, _, hUstar_adj, _⟩ := hU_props t ht
        have hF_s : ∀ a b : M, inner ℂ (F t a) b = inner ℂ a (F t b) := hF_sym t ht0
        change inner ℂ (Ustar t (F t (U t u))) v = inner ℂ u (Ustar t (F t (U t v)))
        rw [hUstar_adj, hF_s (U t u) (U t v), ← inner_conj_symm (U t u),
          ← hUstar_adj, inner_conj_symm]
      have hB_presS : ∀ t ∈ Set.Ioo (-ε₁) ε₁, ∀ u : S, B t (u : M) ∈ S := by
        intro t ht u
        have hcomm := (hU_props t ht).2.2.2.2
        have hP0u : P₀ (u : M) = (u : M) := by
          simp [P₀, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u]
        have hPB : P₀ (B t (u : M)) = B t (u : M) := by
          have h1 := congrArg (fun f : M →L[ℂ] M => f (u : M)) hcomm
          change B t (P₀ (u : M)) = P₀ (B t (u : M)) at h1
          rw [hP0u] at h1
          exact h1.symm
        rw [← hPB]
        exact (S.orthogonalProjectionOnto (B t (u : M))).2
      have hB_presSorth : ∀ t ∈ Set.Ioo (-ε₁) ε₁, ∀ u : Sᗮ, B t (u : M) ∈ Sᗮ := by
        intro t ht u
        rw [Submodule.mem_orthogonal]
        intro v hv
        have hsym : inner ℂ v (B t (u : M)) = inner ℂ (B t v) (u : M) :=
          (hB_sym t ht v (u : M)).symm
        rw [hsym]
        exact (Submodule.mem_orthogonal S (u : M)).mp u.2 (B t v) (hB_presS t ht ⟨v, hv⟩)
      -- Push `S` and `Sᗮ` into `ℋ` via `submoduleMapEquiv` to apply the strong IH.
      let S₁' : Submodule ℂ ℋ := S.map M.subtype
      let S₂' : Submodule ℂ ℋ := Sᗮ.map M.subtype
      let e₁ : S ≃ₗᵢ[ℂ] S₁' := submoduleMapEquiv M S
      let e₂ : Sᗮ ≃ₗᵢ[ℂ] S₂' := submoduleMapEquiv M Sᗮ
      let n₁ : ℕ := Module.finrank ℂ S
      let n₂ : ℕ := Module.finrank ℂ Sᗮ
      have hn_sum : n₁ + n₂ = n := by
        rw [← hdim]
        exact S.finrank_add_finrank_orthogonal
      have hn₁_pos : 0 < n₁ := hS_pos
      have hn₁_lt : n₁ < n := hS_lt
      have hn₂_lt : n₂ < n := by omega
      have hdim₁ : Module.finrank ℂ S₁' = n₁ := e₁.toLinearEquiv.finrank_eq.symm
      have hdim₂ : Module.finrank ℂ S₂' = n₂ := e₂.toLinearEquiv.finrank_eq.symm
      -- Define continuous linear compressions `B₁ : ℝ → (S₁' →L[ℂ] S₁')` and `B₂`.
      let ι₁ : S₁' →L[ℂ] M := S.subtypeL.comp e₁.symm.toContinuousLinearEquiv.toContinuousLinearMap
      let π₁ : M →L[ℂ] S₁' :=
        e₁.toContinuousLinearEquiv.toContinuousLinearMap.comp S.orthogonalProjectionOnto
      let ι₂ : S₂' →L[ℂ] M := Sᗮ.subtypeL.comp e₂.symm.toContinuousLinearEquiv.toContinuousLinearMap
      let π₂ : M →L[ℂ] S₂' :=
        e₂.toContinuousLinearEquiv.toContinuousLinearMap.comp Sᗮ.orthogonalProjectionOnto
      let B₁ : ℝ → (S₁' →L[ℂ] S₁') := fun t => π₁.comp ((B t).comp ι₁)
      let B₂ : ℝ → (S₂' →L[ℂ] S₂') := fun t => π₂.comp ((B t).comp ι₂)
      have hB₁_ana : AnalyticOnNhd ℝ B₁ (Set.Ioo (-ε₁) ε₁) :=
        analyticOnNhd_sandwich hB_ana π₁ ι₁
      have hB₂_ana : AnalyticOnNhd ℝ B₂ (Set.Ioo (-ε₁) ε₁) :=
        analyticOnNhd_sandwich hB_ana π₂ ι₂
      have hB₁_act : ∀ t ∈ Set.Ioo (-ε₁) ε₁, ∀ u : S₁', ι₁ (B₁ t u) = B t (ι₁ u) := by
        intro t ht u
        have hmem : B t (ι₁ u) ∈ S := hB_presS t ht (e₁.symm u)
        simp only [B₁, ι₁, π₁, ContinuousLinearMap.comp_apply,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.symm_apply_apply]
        exact congrArg Subtype.val
          (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨B t (ι₁ u), hmem⟩)
      have hB₂_act : ∀ t ∈ Set.Ioo (-ε₁) ε₁, ∀ u : S₂', ι₂ (B₂ t u) = B t (ι₂ u) := by
        intro t ht u
        have hmem : B t (ι₂ u) ∈ Sᗮ := hB_presSorth t ht (e₂.symm u)
        simp only [B₂, ι₂, π₂, ContinuousLinearMap.comp_apply,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.symm_apply_apply]
        exact congrArg Subtype.val
          (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨B t (ι₂ u), hmem⟩)
      have hι₁_inner : ∀ u v : S₁', inner ℂ (ι₁ u) (ι₁ v) = inner ℂ u v := fun _ _ => rfl
      have hι₂_inner : ∀ u v : S₂', inner ℂ (ι₂ u) (ι₂ v) = inner ℂ u v := fun _ _ => rfl
      have hB₁_sym : ∀ t ∈ Set.Ioo (-ε₁) ε₁, (B₁ t).toLinearMap.IsSymmetric := by
        intro t ht u v
        change inner ℂ (B₁ t u) v = inner ℂ u (B₁ t v)
        rw [← hι₁_inner, ← hι₁_inner, hB₁_act t ht u, hB₁_act t ht v]
        exact hB_sym t ht (ι₁ u) (ι₁ v)
      have hB₂_sym : ∀ t ∈ Set.Ioo (-ε₁) ε₁, (B₂ t).toLinearMap.IsSymmetric := by
        intro t ht u v
        change inner ℂ (B₂ t u) v = inner ℂ u (B₂ t v)
        rw [← hι₂_inner, ← hι₂_inner, hB₂_act t ht u, hB₂_act t ht v]
        exact hB_sym t ht (ι₂ u) (ι₂ v)
      obtain ⟨ε₂, lam₁, φ₁, hε₂_pos, hε₂_le, h₁_ana, h₁_ev⟩ :=
        ih n₁ hn₁_lt S₁' hdim₁ B₁ ε₁ hε₁_pos hB₁_ana hB₁_sym
      obtain ⟨ε₃, lam₂, φ₂, hε₃_pos, hε₃_le, h₂_ana, h₂_ev⟩ :=
        ih n₂ hn₂_lt S₂' hdim₂ B₂ ε₁ hε₁_pos hB₂_ana hB₂_sym
      let ε : ℝ := min ε₂ ε₃
      have hε_pos : 0 < ε := lt_min hε₂_pos hε₃_pos
      have hε_le1 : ε ≤ ε₁ := le_trans (min_le_left _ _) hε₂_le
      have hε_le0 : ε ≤ δ₀ := le_trans hε_le1 hε₁_le
      let idx : Fin n ≃ Fin (n₁ + n₂) := finCongr hn_sum.symm
      let lam : Fin n → ℝ → ℝ := fun i =>
        Fin.addCases lam₁ lam₂ (idx i)
      let φM : Fin n → ℝ → M := fun i t =>
        Fin.addCases (fun a => ι₁ (φ₁ a t)) (fun b => ι₂ (φ₂ b t)) (idx i)
      let ψ : Fin n → ℝ → M := fun i t => U t (φM i t)
      have hU_ana' : AnalyticOnNhd ℝ U (Set.Ioo (-ε) ε) :=
        hU_ana.mono (Set.Ioo_subset_Ioo (by linarith) hε_le1)
      refine ⟨ε, lam, ψ, hε_pos, hε_le0, ?_, ?_⟩
      · intro i
        refine Fin.addCases (motive := fun k =>
            AnalyticOnNhd ℝ (Fin.addCases lam₁ lam₂ k) (Set.Ioo (-ε) ε) ∧
            AnalyticOnNhd ℝ (fun t => U t (Fin.addCases (fun a => ι₁ (φ₁ a t))
              (fun b => ι₂ (φ₂ b t)) k)) (Set.Ioo (-ε) ε)) ?_ ?_ (idx i)
        · intro a
          simp only [Fin.addCases_left]
          refine ⟨(h₁_ana a).1.mono (Set.Ioo_subset_Ioo (by linarith [min_le_left ε₂ ε₃])
            (min_le_left _ _)), analyticOnNhd_clm_apply hU_ana' ?_⟩
          exact analyticOnNhd_clm_comp
            ((h₁_ana a).2.mono (Set.Ioo_subset_Ioo (by linarith [min_le_left ε₂ ε₃])
              (min_le_left _ _))) (ι₁.restrictScalars ℝ)
        · intro b
          simp only [Fin.addCases_right]
          refine ⟨(h₂_ana b).1.mono (Set.Ioo_subset_Ioo (by linarith [min_le_right ε₂ ε₃])
            (min_le_right _ _)), analyticOnNhd_clm_apply hU_ana' ?_⟩
          exact analyticOnNhd_clm_comp
            ((h₂_ana b).2.mono (Set.Ioo_subset_Ioo (by linarith [min_le_right ε₂ ε₃])
              (min_le_right _ _))) (ι₂.restrictScalars ℝ)
      · intro t ht
        have ht1 : t ∈ Set.Ioo (-ε₁) ε₁ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have ht2 : t ∈ Set.Ioo (-ε₂) ε₂ :=
          ⟨by linarith [ht.1, min_le_left ε₂ ε₃], by linarith [ht.2, min_le_left ε₂ ε₃]⟩
        have ht3 : t ∈ Set.Ioo (-ε₃) ε₃ :=
          ⟨by linarith [ht.1, min_le_right ε₂ ε₃], by linarith [ht.2, min_le_right ε₂ ε₃]⟩
        obtain ⟨_, hU_Ustar, hU_isom, _, _⟩ := hU_props t ht1
        obtain ⟨h₁_on, h₁_eig⟩ := h₁_ev t ht2
        obtain ⟨h₂_on, h₂_eig⟩ := h₂_ev t ht3
        have hφM_on : Orthonormal ℂ (fun i : Fin n => φM i t) := by
          rw [orthonormal_iff_ite]
          intro i j
          have hgoal : ∀ k l : Fin (n₁ + n₂),
              inner ℂ (Fin.addCases (motive := fun _ => M)
                  (fun a => ι₁ (φ₁ a t)) (fun b => ι₂ (φ₂ b t)) k)
                (Fin.addCases (motive := fun _ => M)
                  (fun a => ι₁ (φ₁ a t)) (fun b => ι₂ (φ₂ b t)) l) =
                if k = l then (1 : ℂ) else 0 := by
            intro k l
            cases k using Fin.addCases with
            | left a =>
              cases l using Fin.addCases with
              | left a' =>
                simp only [Fin.addCases_left, hι₁_inner, orthonormal_iff_ite.mp h₁_on a a',
                  Fin.castAdd_inj]
              | right b' =>
                have hne_idx : Fin.castAdd n₂ a ≠ Fin.natAdd n₁ b' := by
                  intro h; have := congrArg Fin.val h; simp at this; omega
                simp only [Fin.addCases_left, Fin.addCases_right, hne_idx, ↓reduceIte]
                have hmem1 : ι₁ (φ₁ a t) ∈ S := (e₁.symm (φ₁ a t)).2
                have hmem2 : ι₂ (φ₂ b' t) ∈ Sᗮ := (e₂.symm (φ₂ b' t)).2
                exact (Submodule.mem_orthogonal S _).mp hmem2 _ hmem1
            | right b =>
              cases l using Fin.addCases with
              | left a' =>
                have hne_idx : Fin.natAdd n₁ b ≠ Fin.castAdd n₂ a' := by
                  intro h; have := congrArg Fin.val h; simp at this; omega
                simp only [Fin.addCases_left, Fin.addCases_right, hne_idx, ↓reduceIte]
                have hmem1 : ι₁ (φ₁ a' t) ∈ S := (e₁.symm (φ₁ a' t)).2
                have hmem2 : ι₂ (φ₂ b t) ∈ Sᗮ := (e₂.symm (φ₂ b t)).2
                exact (Submodule.mem_orthogonal' S _).mp hmem2 _ hmem1
              | right b' =>
                simp only [Fin.addCases_right, hι₂_inner, orthonormal_iff_ite.mp h₂_on b b',
                  Fin.natAdd_inj]
          simpa only [φM, idx.injective.eq_iff] using hgoal (idx i) (idx j)
        constructor
        · rw [orthonormal_iff_ite]
          intro i j
          simp only [ψ, hU_isom]
          exact orthonormal_iff_ite.mp hφM_on i j
        · intro i
          have hB_eig : B t (φM i t) = (lam i t : ℂ) • φM i t := by
            simp only [φM, lam]
            generalize idx i = k
            cases k using Fin.addCases with
            | left a =>
              simp only [Fin.addCases_left, ← hB₁_act t ht1, h₁_eig a, map_smul]
            | right b =>
              simp only [Fin.addCases_right, ← hB₂_act t ht1, h₂_eig b, map_smul]
          have hFU : F t (U t (φM i t)) = U t (B t (φM i t)) := by
            have h1 : U t * B t = F t * U t := by
              simp only [B, ← mul_assoc, hU_Ustar, one_mul]
            exact (congrArg (fun f : M →L[ℂ] M => f (φM i t)) h1).symm
          simp only [ψ, hFU, hB_eig, map_smul]
    -- Now analyze `A 0` on `M`.
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε₀) ε₀ := ⟨by linarith, hε₀⟩
    have hA0_sym : (A 0).toLinearMap.IsSymmetric := hA_sym 0 h0_mem
    let b₀ := hA0_sym.eigenvectorBasis hdim
    let ev₀ := hA0_sym.eigenvalues hdim
    -- Check if `A 0` has two distinct eigenvalues.
    by_cases htwo : ∃ i j : Fin n, ev₀ i ≠ ev₀ j
    · obtain ⟨i₀, j₀, hij⟩ := htwo
      let S := Module.End.eigenspace (A 0).toLinearMap (ev₀ i₀ : ℂ)
      have hS_pos : 0 < Module.finrank ℂ S := by
        have hmem : b₀ i₀ ∈ S := by
          rw [Module.End.mem_eigenspace_iff]
          exact hA0_sym.apply_eigenvectorBasis hdim i₀
        have hne : b₀ i₀ ≠ 0 := by
          intro h0; have := b₀.orthonormal.1 i₀; rw [h0, norm_zero] at this; norm_num at this
        have : Nontrivial S := ⟨⟨⟨b₀ i₀, hmem⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
        exact Module.finrank_pos
      have hS_lt : Module.finrank ℂ S < n := by
        have hmem : b₀ j₀ ∈ Sᗮ := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          rw [Module.End.mem_eigenspace_iff] at hu
          have h1 : (ev₀ i₀ : ℂ) * inner ℂ u (b₀ j₀) = (ev₀ j₀ : ℂ) * inner ℂ u (b₀ j₀) := by
            have hsym_eq : inner ℂ (A 0 u) (b₀ j₀) = inner ℂ u (A 0 (b₀ j₀)) := hA0_sym u (b₀ j₀)
            have hu' : A 0 u = (ev₀ i₀ : ℂ) • u := hu
            have hbj : A 0 (b₀ j₀) = (ev₀ j₀ : ℂ) • b₀ j₀ := hA0_sym.apply_eigenvectorBasis hdim j₀
            rw [hu', hbj, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym_eq
            exact hsym_eq
          have hne_ev : (ev₀ i₀ : ℂ) - (ev₀ j₀ : ℂ) ≠ 0 := by
            intro h0; exact hij (by exact_mod_cast sub_eq_zero.mp h0)
          exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left hne_ev
        have hne : b₀ j₀ ≠ 0 := by
          intro h0; have := b₀.orthonormal.1 j₀; rw [h0, norm_zero] at this; norm_num at this
        have : Nontrivial Sᗮ := ⟨⟨⟨b₀ j₀, hmem⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
        have hpos_orth : 0 < Module.finrank ℂ Sᗮ := Module.finrank_pos
        have hsum : Module.finrank ℂ S + Module.finrank ℂ Sᗮ = n := by
          rw [← hdim]; exact S.finrank_add_finrank_orthogonal
        omega
      exact hsplit A ε₀ hε₀ hA_ana hA_sym (ev₀ i₀) hS_pos hS_lt
    · -- Scalar case: subtract the normalized trace `c(t) = (∑ i, Re ⟪b₀ i, A t (b₀ i)⟫) / n`.
      let trC : (M →L[ℂ] M) →L[ℂ] ℂ :=
        ∑ i : Fin n, (innerSL ℂ (b₀ i)).comp (ContinuousLinearMap.apply ℂ M (b₀ i))
      let trR : (M →L[ℂ] M) →L[ℝ] ℝ := Complex.reCLM.comp (trC.restrictScalars ℝ)
      let c : ℝ → ℝ := fun t => trR (A t) / (n : ℝ)
      have htrR_ana : AnalyticOnNhd ℝ (fun t => trR (A t)) (Set.Ioo (-ε₀) ε₀) := by
        have hfun : (fun t => trR (A t)) =
            fun t => ∑ i : Fin n, (inner ℂ (b₀ i) (A t (b₀ i))).re := by
          ext t; simp [trR, trC]
        rw [hfun]
        have hterm : ∀ i : Fin n,
            AnalyticOnNhd ℝ (fun t => (inner ℂ (b₀ i) (A t (b₀ i))).re) (Set.Ioo (-ε₀) ε₀) :=
          fun i => analyticOnNhd_re_clm (analyticOnNhd_clm_apply hA_ana analyticOnNhd_const)
            (innerSL ℂ (b₀ i))
        have hsum : ∀ s : Finset (Fin n),
            AnalyticOnNhd ℝ (fun t => ∑ i ∈ s, (inner ℂ (b₀ i) (A t (b₀ i))).re)
              (Set.Ioo (-ε₀) ε₀) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using (analyticOnNhd_const (v := (0 : ℝ)))
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (hterm a).add ih
        exact hsum Finset.univ
      have hc_ana : AnalyticOnNhd ℝ c (Set.Ioo (-ε₀) ε₀) :=
        htrR_ana.div (analyticOnNhd_const (v := (n : ℝ))) fun _ _ => Nat.cast_ne_zero.mpr hn0
      let Atilde : ℝ → (M →L[ℂ] M) := fun t => A t - (c t) • (1 : M →L[ℂ] M)
      have hsmul_id_ana : AnalyticOnNhd ℝ (fun t => (c t) • (1 : M →L[ℂ] M)) (Set.Ioo (-ε₀) ε₀) :=
        analyticOnNhd_real_smul_const hc_ana (1 : M →L[ℂ] M)
      have hAtilde_ana : AnalyticOnNhd ℝ Atilde (Set.Ioo (-ε₀) ε₀) :=
        hA_ana.sub hsmul_id_ana
      have hAtilde_sym : ∀ t ∈ Set.Ioo (-ε₀) ε₀, (Atilde t).toLinearMap.IsSymmetric := by
        intro t ht u v
        change inner ℂ (A t u - (c t) • u) v = inner ℂ u (A t v - (c t) • v)
        rw [← Complex.coe_smul, ← Complex.coe_smul]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal]
        exact congrArg (· - (c t : ℂ) * inner ℂ u v) (hA_sym t ht u v)
      have htr_sym : ∀ (T : M →L[ℂ] M) (hT : T.toLinearMap.IsSymmetric),
          trC T = ∑ j : Fin n, (hT.eigenvalues hdim j : ℂ) := by
        intro T hT
        let bT := hT.eigenvectorBasis hdim
        let evT := hT.eigenvalues hdim
        have htr_def : trC T = ∑ i : Fin n, inner ℂ (b₀ i) (T (b₀ i)) := by
          simp [trC]
        rw [htr_def]
        have hexpand : ∀ i : Fin n, inner ℂ (b₀ i) (T (b₀ i)) =
            ∑ j : Fin n, (evT j : ℂ) * (inner ℂ (b₀ i) (bT j) * inner ℂ (bT j) (b₀ i)) := by
          intro i
          conv_lhs => arg 3; rw [← bT.sum_repr' (b₀ i)]
          simp only [map_sum, map_smul, inner_sum, inner_smul_right]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hTj : T (bT j) = (evT j : ℂ) • bT j := hT.apply_eigenvectorBasis hdim j
          rw [hTj, inner_smul_right]
          ring
        simp_rw [hexpand]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
        have hparseval : ∑ i : Fin n, inner ℂ (b₀ i) (bT j) * inner ℂ (bT j) (b₀ i) = 1 := by
          have h1 : inner ℂ (bT j) (bT j) =
              ∑ i : Fin n, inner ℂ (b₀ i) (bT j) * inner ℂ (bT j) (b₀ i) := by
            conv_lhs => arg 3; rw [← b₀.sum_repr' (bT j)]
            simp only [inner_sum, inner_smul_right]
          rw [← h1, inner_self_eq_norm_sq_to_K, bT.orthonormal.1 j]
          simp
        rw [hparseval, mul_one]
      have hsmul_coe : ∀ (r : ℝ) (T : M →L[ℂ] M), r • T = (r : ℂ) • T := fun r T => by
        refine ContinuousLinearMap.ext fun v => ?_
        simp [Complex.coe_smul]
      have hAtilde_tr : ∀ t ∈ Set.Ioo (-ε₀) ε₀, trC (Atilde t) = 0 := by
        intro t ht
        have h1 : trC (1 : M →L[ℂ] M) = (n : ℂ) := by
          simp [trC, inner_self_eq_norm_sq_to_K, b₀.orthonormal.1]
        have htrA : trC (A t) = (trR (A t) : ℂ) := by
          have h := htr_sym (A t) (hA_sym t ht)
          have hre : trR (A t) = ∑ j : Fin n, (hA_sym t ht).eigenvalues hdim j := by
            change (trC (A t)).re = _
            rw [h, Complex.re_sum]
            simp
          rw [h, hre, Complex.ofReal_sum]
        change trC (A t - (c t) • (1 : M →L[ℂ] M)) = 0
        rw [hsmul_coe, map_sub, map_smul, htrA, h1]
        simp only [c, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_natCast]
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        field_simp
        ring
      by_cases hall0 : ∀ t ∈ Set.Ioo (-ε₀) ε₀, Atilde t = 0
      · -- Identically scalar: `A t = c t • 1`.
        let b := (stdOrthonormalBasis ℂ M).reindex (finCongr hdim)
        refine ⟨ε₀, fun _ => c, fun i _ => b i, hε₀, le_rfl,
          fun _ => ⟨hc_ana, analyticOnNhd_const⟩, fun t ht => ⟨b.orthonormal, fun i => ?_⟩⟩
        have h0 := hall0 t ht
        have hAt : A t = (c t) • (1 : M →L[ℂ] M) := sub_eq_zero.mp h0
        rw [hAt, smul_apply, one_apply_eq_self, Complex.coe_smul]
      · -- Nonzero traceless part: factor out leading power `t^k`.
        push Not at hall0
        obtain ⟨k, ε₁, B, hε₁_pos, hε₁_le, hB_ana, hB0_ne, hfactor⟩ :=
          analyticOnNhd_factor_pow_zero (E := M →L[ℂ] M) hε₀ hAtilde_ana hall0
        have hB_sym : ∀ t ∈ Set.Ioo (-ε₁) ε₁, (B t).toLinearMap.IsSymmetric := by
          intro t ht
          by_cases ht0 : t = 0
          · subst ht0
            intro u v
            let seq : ℕ → ℝ := fun m => ε₁ / ((m : ℝ) + 2)
            have hseq_mem : ∀ m, seq m ∈ Set.Ioo (-ε₁) ε₁ := fun m => by
              have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
              have hlt : seq m < ε₁ := by
                rw [div_lt_iff₀ hpos]; nlinarith
              exact ⟨by linarith [div_pos hε₁_pos hpos], hlt⟩
            have hseq_ne : ∀ m, seq m ≠ 0 := fun m => (div_pos hε₁_pos (by positivity)).ne'
            have hseq_tend : Tendsto seq atTop (𝓝 0) := by
              have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              simpa [seq, div_eq_mul_inv] using h1.const_mul ε₁
            have hB_seq_sym : ∀ m, inner ℂ (B (seq m) u) v = inner ℂ u (B (seq m) v) := by
              intro m
              have hm := hseq_mem m
              have hm0 : seq m ∈ Set.Ioo (-ε₀) ε₀ := ⟨by linarith [hm.1], by linarith [hm.2]⟩
              have hpow_ne : (seq m) ^ k ≠ 0 := pow_ne_zero k (hseq_ne m)
              have hBm : B (seq m) = ((seq m) ^ k)⁻¹ • Atilde (seq m) := by
                rw [hfactor (seq m) hm, inv_smul_smul₀ hpow_ne]
              rw [hBm, smul_apply, smul_apply, ← Complex.coe_smul, ← Complex.coe_smul,
                inner_smul_left, inner_smul_right, Complex.conj_ofReal]
              exact congrArg ((((seq m) ^ k)⁻¹ : ℝ) * · : ℂ → ℂ) (hAtilde_sym (seq m) hm0 u v)
            have hB_cont0 : ContinuousAt B 0 := (hB_ana 0 ⟨by linarith, hε₁_pos⟩).continuousAt
            have hL : Tendsto (fun m => inner ℂ (B (seq m) u) v) atTop (𝓝 (inner ℂ (B 0 u) v)) :=
              (((ContinuousLinearMap.apply ℂ M u).continuous.inner
                continuous_const).continuousAt.comp hB_cont0).tendsto.comp hseq_tend
            have hR : Tendsto (fun m => inner ℂ u (B (seq m) v)) atTop (𝓝 (inner ℂ u (B 0 v))) :=
              ((continuous_const.inner
                (ContinuousLinearMap.apply ℂ M v).continuous).continuousAt.comp
                hB_cont0).tendsto.comp hseq_tend
            simp_rw [hB_seq_sym] at hL
            exact tendsto_nhds_unique hL hR
          · intro u v
            have ht0' : t ∈ Set.Ioo (-ε₀) ε₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
            have hpow_ne : t ^ k ≠ 0 := pow_ne_zero k ht0
            have hBt : B t = (t ^ k)⁻¹ • Atilde t := by
              rw [hfactor t ht, inv_smul_smul₀ hpow_ne]
            change inner ℂ (B t u) v = inner ℂ u (B t v)
            rw [hBt, smul_apply, smul_apply, ← Complex.coe_smul, ← Complex.coe_smul,
              inner_smul_left, inner_smul_right, Complex.conj_ofReal]
            exact congrArg (((t ^ k)⁻¹ : ℝ) * · : ℂ → ℂ) (hAtilde_sym t ht0' u v)
        -- Show `trC (B 0) = 0` by continuity from `t ≠ 0`.
        have htrB0 : trC (B 0) = 0 := by
          let seq : ℕ → ℝ := fun m => ε₁ / ((m : ℝ) + 2)
          have hseq_mem : ∀ m, seq m ∈ Set.Ioo (-ε₁) ε₁ := fun m => by
            have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
            have hlt : seq m < ε₁ := by rw [div_lt_iff₀ hpos]; nlinarith
            exact ⟨by linarith [div_pos hε₁_pos hpos], hlt⟩
          have hseq_ne : ∀ m, seq m ≠ 0 := fun m => (div_pos hε₁_pos (by positivity)).ne'
          have hseq_tend : Tendsto seq atTop (𝓝 0) := by
            have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa [seq, div_eq_mul_inv] using h1.const_mul ε₁
          have htr_seq : ∀ m, trC (B (seq m)) = 0 := by
            intro m
            have hm := hseq_mem m
            have hm0 : seq m ∈ Set.Ioo (-ε₀) ε₀ := ⟨by linarith [hm.1], by linarith [hm.2]⟩
            have hpow_ne : (seq m) ^ k ≠ 0 := pow_ne_zero k (hseq_ne m)
            have hBm : B (seq m) = ((seq m) ^ k)⁻¹ • Atilde (seq m) := by
              rw [hfactor (seq m) hm, inv_smul_smul₀ hpow_ne]
            rw [hBm, hsmul_coe, map_smul, hAtilde_tr (seq m) hm0, smul_zero]
          have hB_cont0 : ContinuousAt B 0 := (hB_ana 0 ⟨by linarith, hε₁_pos⟩).continuousAt
          have htend : Tendsto (fun m => trC (B (seq m))) atTop (𝓝 (trC (B 0))) :=
            (trC.continuous.continuousAt.comp hB_cont0).tendsto.comp hseq_tend
          have hzero_seq : (fun m => trC (B (seq m))) = fun _ => 0 := funext htr_seq
          rw [hzero_seq] at htend
          exact tendsto_nhds_unique htend tendsto_const_nhds
        -- Since `B 0` is Hermitian, nonzero, and traceless, it has two distinct eigenvalues.
        have hB0_sym : (B 0).toLinearMap.IsSymmetric := hB_sym 0 ⟨by linarith, hε₁_pos⟩
        let bB := hB0_sym.eigenvectorBasis hdim
        let evB := hB0_sym.eigenvalues hdim
        have htwoB : ∃ i j : Fin n, evB i ≠ evB j := by
          by_contra hall_eq
          push Not at hall_eq
          let i0 : Fin n := ⟨0, hn_pos⟩
          have htr_sum : trC (B 0) = ∑ i : Fin n, (evB i : ℂ) := htr_sym (B 0) hB0_sym
          rw [htrB0] at htr_sum
          have hsum_eq : ∑ i : Fin n, (evB i : ℂ) = (n : ℂ) * (evB i0 : ℂ) := by
            have : ∀ i : Fin n, (evB i : ℂ) = (evB i0 : ℂ) := fun i => by rw [hall_eq i i0]
            simp [this]
          rw [hsum_eq] at htr_sum
          have hev0 : evB i0 = 0 := by
            have h0 : (evB i0 : ℂ) = 0 :=
              (mul_eq_zero.mp htr_sum.symm).resolve_left (Nat.cast_ne_zero.mpr hn0)
            exact_mod_cast h0
          have hB0_eq0 : B 0 = 0 := by
            refine ContinuousLinearMap.ext fun v => ?_
            rw [zero_apply, ← bB.sum_repr' v, map_sum]
            refine Finset.sum_eq_zero fun i _ => ?_
            have hBi : B 0 (bB i) = (evB i : ℂ) • bB i := hB0_sym.apply_eigenvectorBasis hdim i
            rw [map_smul, hBi, hall_eq i i0, hev0, Complex.ofReal_zero, zero_smul, smul_zero]
          exact hB0_ne hB0_eq0
        obtain ⟨i₀, j₀, hij⟩ := htwoB
        let SB := Module.End.eigenspace (B 0).toLinearMap (evB i₀ : ℂ)
        have hSB_pos : 0 < Module.finrank ℂ SB := by
          have hmem : bB i₀ ∈ SB := by
            rw [Module.End.mem_eigenspace_iff]; exact hB0_sym.apply_eigenvectorBasis hdim i₀
          have hne : bB i₀ ≠ 0 := by
            intro h0; have := bB.orthonormal.1 i₀; rw [h0, norm_zero] at this; norm_num at this
          have : Nontrivial SB := ⟨⟨⟨bB i₀, hmem⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
          exact Module.finrank_pos
        have hSB_lt : Module.finrank ℂ SB < n := by
          have hmem : bB j₀ ∈ SBᗮ := by
            rw [Submodule.mem_orthogonal]
            intro u hu
            rw [Module.End.mem_eigenspace_iff] at hu
            have h1 : (evB i₀ : ℂ) * inner ℂ u (bB j₀) = (evB j₀ : ℂ) * inner ℂ u (bB j₀) := by
              have hsym_eq : inner ℂ (B 0 u) (bB j₀) = inner ℂ u (B 0 (bB j₀)) := hB0_sym u (bB j₀)
              have hu' : B 0 u = (evB i₀ : ℂ) • u := hu
              have hBj : B 0 (bB j₀) = (evB j₀ : ℂ) • bB j₀ :=
                hB0_sym.apply_eigenvectorBasis hdim j₀
              rw [hu', hBj, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym_eq
              exact hsym_eq
            have hne_ev : (evB i₀ : ℂ) - (evB j₀ : ℂ) ≠ 0 := by
              intro h0; exact hij (by exact_mod_cast sub_eq_zero.mp h0)
            exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left hne_ev
          have hne : bB j₀ ≠ 0 := by
            intro h0; have := bB.orthonormal.1 j₀; rw [h0, norm_zero] at this; norm_num at this
          have : Nontrivial SBᗮ := ⟨⟨⟨bB j₀, hmem⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
          have hpos_orth : 0 < Module.finrank ℂ SBᗮ := Module.finrank_pos
          have hsum : Module.finrank ℂ SB + Module.finrank ℂ SBᗮ = n := by
            rw [← hdim]; exact SB.finrank_add_finrank_orthogonal
          omega
        obtain ⟨ε, β, ψ, hε_pos, hε_le1, hβψ_ana, hβψ_ev⟩ :=
          hsplit B ε₁ hε₁_pos hB_ana hB_sym (evB i₀) hSB_pos hSB_lt
        have hε_le0 : ε ≤ ε₀ := le_trans hε_le1 hε₁_le
        refine ⟨ε, fun i t => c t + t ^ k * β i t, ψ, hε_pos, hε_le0, ?_, ?_⟩
        · intro i
          refine ⟨(hc_ana.mono (Set.Ioo_subset_Ioo (by linarith) hε_le0)).add
            ((analyticOnNhd_id.pow k).mul (hβψ_ana i).1), (hβψ_ana i).2⟩
        · intro t ht
          have ht1 : t ∈ Set.Ioo (-ε₁) ε₁ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
          obtain ⟨hψ_on, hψ_eig⟩ := hβψ_ev t ht
          refine ⟨hψ_on, fun i => ?_⟩
          have hAt_eq : A t = (c t) • (1 : M →L[ℂ] M) + (t ^ k) • B t := by
            have h := hfactor t ht1
            simp only [Atilde] at h
            exact eq_add_of_sub_eq' h
          rw [hAt_eq, add_apply, smul_apply, one_apply_eq_self, smul_apply, hψ_eig i,
            ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
          simp [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]

end Rellich

section MainTheorem

/-- Quadratic Taylor remainder for a real-analytic scalar function on `(-ε, ε)`:
`f t - (f 0 + t * deriv f 0) = O(t ^ 2)` as `t → 0`. -/
private lemma analyticOnNhd_taylor_two_isBigO {f : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : AnalyticOnNhd ℝ f (Set.Ioo (-ε) ε)) :
    (fun t : ℝ => f t - (f 0 + t * deriv f 0)) =O[𝓝 0] (fun t : ℝ => t ^ 2) := by
  let g : ℝ → ℝ := fun t => f t - (f 0 + t * deriv f 0)
  have hg_ana : AnalyticOnNhd ℝ g (Set.Ioo (-ε) ε) :=
    hf.sub (analyticOnNhd_const.add (analyticOnNhd_id.mul analyticOnNhd_const))
  by_cases h0 : ∀ t ∈ Set.Ioo (-ε) ε, g t = 0
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhds (by linarith : -ε < 0) hε] with t ht
    have hgt : f t - (f 0 + t * deriv f 0) = 0 := h0 t ht
    simp [hgt]
  · push Not at h0
    obtain ⟨k, δ, B, hδ_pos, _, hB_ana, hB0_ne, hfac⟩ :=
      analyticOnNhd_factor_pow_zero (E := ℝ) hε hg_ana h0
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ_pos⟩
    have hg0 : g 0 = 0 := by simp [g]
    have hk_ne0 : k ≠ 0 := by
      intro hk0
      have := hfac 0 h0_mem
      rw [hk0, pow_zero, smul_eq_mul, one_mul, hg0] at this
      exact hB0_ne this.symm
    have hderiv_g0 : deriv g 0 = 0 := by
      have hf_d : HasDerivAt f (deriv f 0) 0 :=
        (hf 0 ⟨by linarith, hε⟩).differentiableAt.hasDerivAt
      have hid : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
      have hlin_d : HasDerivAt (fun t : ℝ => f 0 + t * deriv f 0) (deriv f 0) 0 := by
        have h := (hasDerivAt_const (0 : ℝ) (f 0)).add (hid.mul_const (deriv f 0))
        rw [zero_add, one_mul] at h
        exact h
      have hg_d : HasDerivAt g (deriv f 0 - deriv f 0) 0 := hf_d.sub hlin_d
      rw [sub_self] at hg_d
      exact hg_d.deriv
    have hk_ne1 : k ≠ 1 := by
      intro hk1
      have hB_d : HasDerivAt B (deriv B 0) 0 := (hB_ana 0 h0_mem).differentiableAt.hasDerivAt
      have hid : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
      have hprod_d : HasDerivAt (fun t : ℝ => t * B t) (B 0) 0 := by
        have h := hid.mul hB_d
        rw [one_mul, zero_mul, add_zero] at h
        exact h
      have hev : g =ᶠ[𝓝 0] fun t => t * B t := by
        filter_upwards [Ioo_mem_nhds (by linarith : -δ < 0) hδ_pos] with t ht
        simpa [hk1, pow_one, smul_eq_mul] using hfac t ht
      have hd : deriv g 0 = B 0 := (hprod_d.congr_of_eventuallyEq hev).deriv
      rw [hderiv_g0] at hd
      exact hB0_ne hd.symm
    have hk_ge2 : 2 ≤ k := by omega
    have hB_cont0 : ContinuousAt B 0 := (hB_ana 0 h0_mem).continuousAt
    rw [Metric.continuousAt_iff] at hB_cont0
    obtain ⟨ρ, hρ_pos, hρ⟩ := hB_cont0 1 zero_lt_one
    let r : ℝ := min (min δ ρ) 1
    have hr_pos : 0 < r := lt_min (lt_min hδ_pos hρ_pos) zero_lt_one
    refine Asymptotics.IsBigO.of_bound (‖B 0‖ + 1) ?_
    filter_upwards [Ioo_mem_nhds (by linarith : -r < 0) hr_pos] with t ht
    have ht_abs : |t| < r := abs_lt.mpr ht
    have ht_δ : t ∈ Set.Ioo (-δ) δ :=
      abs_lt.mp (lt_of_lt_of_le ht_abs (le_trans (min_le_left _ _) (min_le_left _ _)))
    have ht_ρ : dist t 0 < ρ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le ht_abs (le_trans (min_le_left _ _) (min_le_right _ _))
    have ht_1 : |t| ≤ 1 := (lt_of_lt_of_le ht_abs (min_le_right _ _)).le
    have hBt_bd : ‖B t‖ ≤ ‖B 0‖ + 1 := by
      have h := hρ ht_ρ
      rw [dist_eq_norm] at h
      have htri := norm_sub_norm_le (B t) (B 0)
      linarith
    have hgt : g t = t ^ 2 * (t ^ (k - 2) * B t) := by
      have h := hfac t ht_δ
      rw [smul_eq_mul] at h
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk_ge2]
      exact h
    change ‖g t‖ ≤ (‖B 0‖ + 1) * ‖t ^ 2‖
    rw [hgt, norm_mul, norm_mul]
    simp only [Real.norm_eq_abs, abs_pow]
    have hpow_le : |t| ^ (k - 2) ≤ 1 := pow_le_one₀ (abs_nonneg t) ht_1
    have hmul_le : |t| ^ (k - 2) * |B t| ≤ |B 0| + 1 := by
      calc |t| ^ (k - 2) * |B t|
          ≤ 1 * (|B 0| + 1) :=
            mul_le_mul hpow_le (by simpa [Real.norm_eq_abs] using hBt_bd) (abs_nonneg _) zero_le_one
        _ = |B 0| + 1 := one_mul _
    calc |t| ^ 2 * (|t| ^ (k - 2) * |B t|)
        ≤ |t| ^ 2 * (|B 0| + 1) := mul_le_mul_of_nonneg_left hmul_le (sq_nonneg _)
      _ = (|B 0| + 1) * |t| ^ 2 := mul_comm _ _

/-- For a finite-dimensional complex inner-product space, Hermitian operators `H₀` and `V`,
and a real eigenvalue `E₀` of `H₀` with full eigenspace of dimension `g ≥ 1`, the compression
`W` of `V` to that eigenspace is Hermitian. Its real eigenvalues `shift`, listed increasingly
with multiplicity, are the first-order energy shifts of `H₀ + λ V`.

There are real-analytic energy and eigenvector branches on an interval about zero, orthonormal
at each parameter, with quadratic big-O energy remainders. Their values at zero form an
orthonormal eigenbasis of `W`. A simple shift determines its normalized zeroth-order state
up to a unit complex phase and gives a linear lower bound on its energy separation from every
other branch emerging from `E₀`. In every orthonormal basis of the full eigenspace, the secular
determinant factors as the product of the shifts minus the spectral parameter, including
multiplicity. Only the shifts are ordered; the energy branches need not remain ordered for
negative parameters.

Sources: T. Kato, *Perturbation Theory for Linear Operators*, 2nd ed., Springer, 1976,
Chapter II, Sections 6.1–6.2, https://doi.org/10.1007/978-3-642-66282-9;
J. J. Sakurai and J. Napolitano, *Modern Quantum Mechanics*, 3rd ed., Cambridge University
Press, 2020, Section 5.2, https://doi.org/10.1017/9781108587280. -/
public theorem degenerate_first_order_rayleigh_schrodinger
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [FiniteDimensional ℂ ℋ] (H₀ V : Module.End ℂ ℋ)
    (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric) (E₀ : ℝ)
    (hE₀ : Module.End.HasEigenvalue H₀ (E₀ : ℂ)) (g : ℕ) (hg : 1 ≤ g)
    (hdim : Module.finrank ℂ (Module.End.eigenspace H₀ (E₀ : ℂ)) = g) :
    let S := Module.End.eigenspace H₀ (E₀ : ℂ)
    let P₀ := S.orthogonalProjectionOnto
    let W : Module.End ℂ S := P₀.toLinearMap ∘ₗ V ∘ₗ S.subtype
    let H : ℝ → Module.End ℂ ℋ := fun t => H₀ + (t : ℂ) • V
    W.IsSymmetric ∧
    ∃ (shift : Fin g → ℝ) (b : OrthonormalBasis (Fin g) ℂ S)
      (energy : Fin g → ℝ → ℝ) (ψ : Fin g → ℝ → ℋ) (ε : ℝ),
      0 < ε ∧
      Monotone shift ∧
      (∀ μ : ℝ, Module.finrank ℂ (Module.End.eigenspace W (μ : ℂ)) =
        Nat.card {i : Fin g // shift i = μ}) ∧
      (∀ i : Fin g, W (b i) = (shift i : ℂ) • b i) ∧
      (∀ i : Fin g, AnalyticOnNhd ℝ (energy i) (Set.Ioo (-ε) ε) ∧
        AnalyticOnNhd ℝ (ψ i) (Set.Ioo (-ε) ε)) ∧
      (∀ t : ℝ, |t| < ε → Orthonormal ℂ (fun i : Fin g => ψ i t) ∧
        ∀ i : Fin g, H t (ψ i t) = (energy i t : ℂ) • ψ i t) ∧
      (∀ i : Fin g, energy i 0 = E₀ ∧ ψ i 0 = (b i : ℋ) ∧
        (fun t : ℝ => energy i t - (E₀ + t * shift i)) =O[𝓝 0]
          (fun t : ℝ => t ^ 2)) ∧
      (∀ i : Fin g, Module.finrank ℂ (Module.End.eigenspace W (shift i : ℂ)) = 1 →
        (∀ u : S, ‖u‖ = 1 → W u = (shift i : ℂ) • u →
          ∃ c : ℂ, ‖c‖ = 1 ∧ u = c • b i) ∧
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
          ∀ j : Fin g, j ≠ i → shift j ≠ shift i ∧
            ∀ t : ℝ, 0 < |t| → |t| < δ →
              |shift i - shift j| / 2 * |t| ≤ |energy i t - energy j t| ∧
              energy i t ≠ energy j t) ∧
      (∀ (φ : OrthonormalBasis (Fin g) ℂ S) (z : ℂ),
        Matrix.det (fun a b : Fin g =>
          inner ℂ (φ a : ℋ) (V (φ b : ℋ)) - (if a = b then z else 0)) =
          ∏ i : Fin g, ((shift i : ℂ) - z)) := by
  have _ := hE₀
  have _ := hg
  have : CompleteSpace ℋ := FiniteDimensional.completeSpace ℂ ℋ
  have : CompleteSpace (Module.End.eigenspace H₀ (E₀ : ℂ)) :=
    FiniteDimensional.completeSpace ℂ _
  intro S P₀ W H
  -- Helper: `inner ℂ (P₀ x) y = inner ℂ x y` for `y ∈ S`.
  have hP0_inner : ∀ (x : ℋ) (y : S), inner ℂ (P₀ x) y = inner ℂ x (y : ℋ) := by
    intro x y
    have horth : x - (P₀ x : ℋ) ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have h0 : inner ℂ (x - (P₀ x : ℋ)) (y : ℋ) = 0 :=
      (Submodule.mem_orthogonal' S _).mp horth (y : ℋ) y.2
    rw [inner_sub_left] at h0
    change inner ℂ (P₀ x : ℋ) (y : ℋ) = inner ℂ x (y : ℋ)
    linear_combination -h0
  -- Step 1: `W` is symmetric.
  have hW_sym : W.IsSymmetric := by
    intro u v
    have h1 : inner ℂ (W u) v = inner ℂ (V (u : ℋ)) (v : ℋ) := hP0_inner (V (u : ℋ)) v
    have h2 : inner ℂ u (W v) = inner ℂ (u : ℋ) (V (v : ℋ)) := by
      change inner ℂ u (P₀ (V (v : ℋ))) = inner ℂ (u : ℋ) (V (v : ℋ))
      rw [← inner_conj_symm, hP0_inner (V (v : ℋ)) u, inner_conj_symm]
    rw [h1, h2]
    exact hV (u : ℋ) (v : ℋ)
  refine ⟨hW_sym, ?_⟩
  -- Step 2: Apply Riesz projection + Kato intertwiner to `Hclm t = H₀ + t • V` at `E₀`.
  let H₀c : ℋ →L[ℂ] ℋ := LinearMap.toContinuousLinearMap H₀
  let Vc : ℋ →L[ℂ] ℋ := LinearMap.toContinuousLinearMap V
  let Hclm : ℝ → (ℋ →L[ℂ] ℋ) := fun t => H₀c + t • Vc
  have hHclm_ana : AnalyticOnNhd ℝ Hclm (Set.Ioo (-1 : ℝ) 1) :=
    analyticOnNhd_const.add (analyticOnNhd_real_smul_const analyticOnNhd_id Vc)
  have hHclm_apply : ∀ (t : ℝ) (v : ℋ), Hclm t v = H t v := by
    intro t v
    change H₀c v + (t • Vc) v = H₀ v + (t : ℂ) • V v
    simp only [smul_apply, ← Complex.coe_smul, H₀c, Vc, LinearMap.coe_toContinuousLinearMap']
  have hHclm_sym : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, (Hclm t).toLinearMap.IsSymmetric := by
    intro t _ u v
    change inner ℂ (Hclm t u) v = inner ℂ u (Hclm t v)
    simp only [hHclm_apply, H, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [hH₀ u v, hV u v]
  have hHclm0 : (Hclm 0).toLinearMap = H₀ := by
    ext v; simp [Hclm, H₀c]
  obtain ⟨ε₁, U, Ustar, hε₁_pos, hε₁_le, hU_ana, hUstar_ana, hU0, _, hU_props⟩ :=
    rieszProj_exists_intertwiner (A := Hclm) (ε₀ := 1) zero_lt_one hHclm_ana hHclm_sym E₀
  have hS_eq : Module.End.eigenspace (Hclm 0).toLinearMap (E₀ : ℂ) = S := by
    rw [hHclm0]
  -- Compress `B t = Ustar t * Hclm t * U t` to `S`.
  let B : ℝ → (ℋ →L[ℂ] ℋ) := fun t => Ustar t * Hclm t * U t
  have hHclm_ana1 : AnalyticOnNhd ℝ Hclm (Set.Ioo (-ε₁) ε₁) :=
    hHclm_ana.mono (Set.Ioo_subset_Ioo (by linarith) hε₁_le)
  -- Step 3: Diagonalize `B_S` on `S` via Rellich's Theorem.
  let B_S : ℝ → (S →L[ℂ] S) := fun t => P₀.comp ((B t).comp S.subtypeL)
  have hB_ana : AnalyticOnNhd ℝ B (Set.Ioo (-ε₁) ε₁) := (hUstar_ana.mul hHclm_ana1).mul hU_ana
  have hBS_ana : AnalyticOnNhd ℝ B_S (Set.Ioo (-ε₁) ε₁) :=
    analyticOnNhd_sandwich hB_ana P₀ S.subtypeL
  have hB_presS : ∀ t ∈ Set.Ioo (-ε₁) ε₁, ∀ u : S, B t (u : ℋ) ∈ S := by
    intro t ht u
    have hcomm := (hU_props t ht).2.2.2.2
    rw [hS_eq] at hcomm
    have hP0u : (S.subtypeL.comp P₀) (u : ℋ) = (u : ℋ) := by
      exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u)
    have hPB : (S.subtypeL.comp P₀) (B t (u : ℋ)) = B t (u : ℋ) := by
      have h1 := congrArg (fun f : ℋ →L[ℂ] ℋ => f (u : ℋ)) hcomm
      change B t ((S.subtypeL.comp P₀) (u : ℋ)) = (S.subtypeL.comp P₀) (B t (u : ℋ)) at h1
      rw [hP0u] at h1
      exact h1.symm
    rw [← hPB]
    exact (P₀ (B t (u : ℋ))).2
  have hBS_act : ∀ t ∈ Set.Ioo (-ε₁) ε₁, ∀ u : S, (B_S t u : ℋ) = B t (u : ℋ) := by
    intro t ht u
    have hmem : B t (u : ℋ) ∈ S := hB_presS t ht u
    exact congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨B t (u : ℋ), hmem⟩)
  have hBS_sym : ∀ t ∈ Set.Ioo (-ε₁) ε₁, (B_S t).toLinearMap.IsSymmetric := by
    intro t ht u v
    obtain ⟨_, _, _, hUstar_adj, _⟩ := hU_props t ht
    have hH_s : ∀ a b : ℋ, inner ℂ (Hclm t a) b = inner ℂ a (Hclm t b) := fun a b => by
      simp only [hHclm_apply, H, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left,
        inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      rw [hH₀ a b, hV a b]
    change inner ℂ ((B_S t u : S) : ℋ) (v : ℋ) = inner ℂ (u : ℋ) ((B_S t v : S) : ℋ)
    rw [hBS_act t ht u, hBS_act t ht v]
    change inner ℂ (Ustar t (Hclm t (U t (u : ℋ)))) (v : ℋ) =
      inner ℂ (u : ℋ) (Ustar t (Hclm t (U t (v : ℋ))))
    rw [hUstar_adj, hH_s, ← inner_conj_symm (U t (u : ℋ)), ← hUstar_adj, inner_conj_symm]
  obtain ⟨ε, energy₀, φ₀, hε_pos, hε_le1, hφ₀_ana, hφ₀_ev⟩ :=
    rellich_analytic_diagonalization_subspace g S hdim B_S ε₁ hε₁_pos hBS_ana hBS_sym
  let ψ₀ : Fin g → ℝ → ℋ := fun i t => U t (φ₀ i t : ℋ)
  have hU_ana' : AnalyticOnNhd ℝ U (Set.Ioo (-ε) ε) :=
    hU_ana.mono (Set.Ioo_subset_Ioo (by linarith) hε_le1)
  have hψ₀_ana : ∀ i : Fin g, AnalyticOnNhd ℝ (ψ₀ i) (Set.Ioo (-ε) ε) := fun i =>
    analyticOnNhd_clm_apply hU_ana'
      (analyticOnNhd_clm_comp (hφ₀_ana i).2 (S.subtypeL.restrictScalars ℝ))
  have hψ₀_ev : ∀ t ∈ Set.Ioo (-ε) ε, Orthonormal ℂ (fun i : Fin g => ψ₀ i t) ∧
      ∀ i : Fin g, H t (ψ₀ i t) = (energy₀ i t : ℂ) • ψ₀ i t := by
    intro t ht
    have ht1 : t ∈ Set.Ioo (-ε₁) ε₁ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨_, hU_Ustar, hU_isom, _, _⟩ := hU_props t ht1
    obtain ⟨hφ_on, hφ_eig⟩ := hφ₀_ev t ht
    constructor
    · rw [orthonormal_iff_ite]
      intro i j
      simp only [ψ₀, hU_isom]
      exact orthonormal_iff_ite.mp hφ_on i j
    · intro i
      rw [← hHclm_apply]
      have hBU : Hclm t (U t (φ₀ i t : ℋ)) = U t (B t (φ₀ i t : ℋ)) := by
        have h1 : U t * B t = Hclm t * U t := by
          simp only [B, ← mul_assoc, hU_Ustar, one_mul]
        exact (congrArg (fun f : ℋ →L[ℂ] ℋ => f (φ₀ i t : ℋ)) h1).symm
      rw [hBU, ← hBS_act t ht1 (φ₀ i t), hφ_eig i]
      simp [ψ₀]
  -- Step 4: Values at `t = 0` and first-order Hellmann-Feynman relation.
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε_pos⟩
  have hψ₀_0 : ∀ i : Fin g, ψ₀ i 0 = (φ₀ i 0 : ℋ) := fun i => by
    simp [ψ₀, hU0]
  have henergy₀_0 : ∀ i : Fin g, energy₀ i 0 = E₀ := by
    intro i
    have heig := (hψ₀_ev 0 h0_mem).2 i
    have hH0 : H 0 (ψ₀ i 0) = H₀ (φ₀ i 0 : ℋ) := by simp [H, hψ₀_0 i]
    have hmemS : H₀ (φ₀ i 0 : ℋ) = (E₀ : ℂ) • (φ₀ i 0 : ℋ) :=
      Module.End.mem_eigenspace_iff.mp (φ₀ i 0).2
    rw [hH0, hmemS, hψ₀_0 i] at heig
    have hne : (φ₀ i 0 : ℋ) ≠ 0 := by
      intro h0
      have h1 := (hφ₀_ev 0 h0_mem).1.1 i
      have : ‖φ₀ i 0‖ = 0 := by simp [h0]
      linarith
    have hsub : ((E₀ : ℂ) - (energy₀ i 0 : ℂ)) • (φ₀ i 0 : ℋ) = 0 := by
      rw [sub_smul, heig, sub_self]
    have hsc : (E₀ : ℂ) - (energy₀ i 0 : ℂ) = 0 := (smul_eq_zero.mp hsub).resolve_right hne
    exact (by exact_mod_cast sub_eq_zero.mp hsc : E₀ = energy₀ i 0).symm
  let shift₀ : Fin g → ℝ := fun i => deriv (energy₀ i) 0
  have hW_eig₀ : ∀ i : Fin g, W (φ₀ i 0) = (shift₀ i : ℂ) • φ₀ i 0 := by
    intro i
    -- Differentiate `t ↦ Hclm t (ψ₀ i t) = (energy₀ i t : ℂ) • ψ₀ i t` at `t = 0`.
    have hψ_d : HasDerivAt (ψ₀ i) (deriv (ψ₀ i) 0) 0 :=
      (hψ₀_ana i 0 h0_mem).differentiableAt.hasDerivAt
    have he_d : HasDerivAt (energy₀ i) (shift₀ i) 0 :=
      ((hφ₀_ana i).1 0 h0_mem).differentiableAt.hasDerivAt
    have hLHS_d : HasDerivAt (fun t : ℝ => Hclm t (ψ₀ i t))
        (H₀ (deriv (ψ₀ i) 0) + V (φ₀ i 0 : ℋ)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => H₀c (ψ₀ i t)) (H₀c (deriv (ψ₀ i) 0)) 0 :=
        (H₀c.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hψ_d
      have hVψ_d : HasDerivAt (fun t : ℝ => Vc (ψ₀ i t)) (Vc (deriv (ψ₀ i) 0)) 0 :=
        (Vc.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hψ_d
      have hid : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
      have h2 : HasDerivAt (fun t : ℝ => t • Vc (ψ₀ i t)) (Vc (ψ₀ i 0)) 0 := by
        have h := hid.smul hVψ_d
        rw [zero_smul, one_smul, zero_add] at h
        exact h
      have hsum : HasDerivAt (fun t : ℝ => H₀c (ψ₀ i t) + t • Vc (ψ₀ i t))
          (H₀c (deriv (ψ₀ i) 0) + Vc (ψ₀ i 0)) 0 := h1.add h2
      have hfun : (fun t : ℝ => Hclm t (ψ₀ i t)) =
          fun t : ℝ => H₀c (ψ₀ i t) + t • Vc (ψ₀ i t) := by
        ext t; simp [Hclm]
      rw [hfun]
      simpa only [hψ₀_0 i, H₀c, Vc, LinearMap.coe_toContinuousLinearMap'] using hsum
    have hRHS_d : HasDerivAt (fun t : ℝ => (energy₀ i t : ℂ) • ψ₀ i t)
        ((shift₀ i : ℂ) • (φ₀ i 0 : ℋ) + (E₀ : ℂ) • deriv (ψ₀ i) 0) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (energy₀ i t) • ψ₀ i t)
          (shift₀ i • ψ₀ i 0 + energy₀ i 0 • deriv (ψ₀ i) 0) 0 := by
        have h := he_d.smul hψ_d
        rw [add_comm] at h
        exact h
      have hfun : (fun t : ℝ => (energy₀ i t : ℂ) • ψ₀ i t) =
          fun t : ℝ => (energy₀ i t) • ψ₀ i t := by
        ext t; exact Complex.coe_smul _ _
      rw [hfun]
      simpa only [Complex.coe_smul, hψ₀_0 i, henergy₀_0 i] using h1
    have hev_eq : (fun t : ℝ => Hclm t (ψ₀ i t)) =ᶠ[𝓝 0]
        (fun t : ℝ => (energy₀ i t : ℂ) • ψ₀ i t) := by
      filter_upwards [Ioo_mem_nhds (by linarith : -ε < 0) hε_pos] with t ht
      rw [hHclm_apply, (hψ₀_ev t ht).2 i]
    have hderiv_eq : H₀ (deriv (ψ₀ i) 0) + V (φ₀ i 0 : ℋ) =
        (shift₀ i : ℂ) • (φ₀ i 0 : ℋ) + (E₀ : ℂ) • deriv (ψ₀ i) 0 :=
      (hLHS_d.congr_of_eventuallyEq hev_eq.symm).unique hRHS_d
    -- Test against every `u : S` using inner product.
    refine ext_inner_left ℂ fun u => ?_
    have huS : H₀ (u : ℋ) = (E₀ : ℂ) • (u : ℋ) := Module.End.mem_eigenspace_iff.mp u.2
    have hcancel : inner ℂ (u : ℋ) (H₀ (deriv (ψ₀ i) 0)) =
        inner ℂ (u : ℋ) ((E₀ : ℂ) • deriv (ψ₀ i) 0) := by
      rw [← hH₀ (u : ℋ) (deriv (ψ₀ i) 0), huS, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
    have hinner := congrArg (inner ℂ (u : ℋ)) hderiv_eq
    simp only [inner_add_right] at hinner
    rw [hcancel] at hinner
    have hV_eq : inner ℂ (u : ℋ) (V (φ₀ i 0 : ℋ)) =
        inner ℂ (u : ℋ) ((shift₀ i : ℂ) • (φ₀ i 0 : ℋ)) := by
      linear_combination hinner
    have hW_inner : inner ℂ u (W (φ₀ i 0)) = inner ℂ (u : ℋ) (V (φ₀ i 0 : ℋ)) := by
      change inner ℂ u (P₀ (V (φ₀ i 0 : ℋ))) = _
      rw [← inner_conj_symm, hP0_inner (V (φ₀ i 0 : ℋ)) u, inner_conj_symm]
    rw [hW_inner, hV_eq]
    rfl
  -- Step 5: Sort branches so `shift` is `Monotone` via `Tuple.sort shift₀`.
  let σ : Fin g ≃ Fin g := Tuple.sort shift₀
  let shift : Fin g → ℝ := shift₀ ∘ σ
  let energy : Fin g → ℝ → ℝ := fun i => energy₀ (σ i)
  let ψ : Fin g → ℝ → ℋ := fun i => ψ₀ (σ i)
  have hφ_on0 : Orthonormal ℂ (fun i : Fin g => φ₀ (σ i) 0) :=
    (hφ₀_ev 0 h0_mem).1.comp σ σ.injective
  have : Nonempty (Fin g) := ⟨⟨0, by omega⟩⟩
  have hcard_eq : Fintype.card (Fin g) = Module.finrank ℂ S := by
    rw [Fintype.card_fin, hdim]
  let b0 := basisOfOrthonormalOfCardEqFinrank hφ_on0 hcard_eq
  have hb0_on : Orthonormal ℂ b0 := by
    simpa only [b0, coe_basisOfOrthonormalOfCardEqFinrank] using hφ_on0
  let b : OrthonormalBasis (Fin g) ℂ S := b0.toOrthonormalBasis hb0_on
  have hb_apply : ∀ i : Fin g, b i = φ₀ (σ i) 0 := fun i => by
    simp [b, b0, coe_basisOfOrthonormalOfCardEqFinrank]
  have hshift_mono : Monotone shift := Tuple.monotone_sort shift₀
  have hW_b : ∀ i : Fin g, W (b i) = (shift i : ℂ) • b i := fun i => by
    rw [hb_apply i]; exact hW_eig₀ (σ i)
  -- Step 6: Eigenspace dimension `finrank (eigenspace W μ) = Nat.card {i // shift i = μ}`.
  have hdim_eig : ∀ μ : ℝ, Module.finrank ℂ (Module.End.eigenspace W (μ : ℂ)) =
      Nat.card {i : Fin g // shift i = μ} := by
    intro μ
    let idxμ : Set (Fin g) := {i : Fin g | shift i = μ}
    have heig_eq_span : Module.End.eigenspace W (μ : ℂ) = Submodule.span ℂ (b '' idxμ) := by
      apply le_antisymm
      · intro u hu
        rw [Module.End.mem_eigenspace_iff] at hu
        rw [← b.sum_repr' u]
        refine Submodule.sum_mem _ fun i _ => ?_
        by_cases hi : shift i = μ
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
        · have hcoeff : inner ℂ (b i) u = 0 := by
            have h1 : (shift i : ℂ) * inner ℂ (b i) u = (μ : ℂ) * inner ℂ (b i) u := by
              have hsym := hW_sym (b i) u
              rw [hW_b i, hu, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym
              exact hsym
            have hne : (shift i : ℂ) - (μ : ℂ) ≠ 0 := by
              intro h0; exact hi (by exact_mod_cast sub_eq_zero.mp h0)
            exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left hne
          rw [hcoeff, zero_smul]
          exact Submodule.zero_mem _
      · rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, hW_b i, hi]
    rw [heig_eq_span]
    have hli : LinearIndependent ℂ (fun p : {i : Fin g // shift i = μ} => b p.1) :=
      b.toBasis.linearIndependent.comp (Subtype.val) Subtype.val_injective
    have hrange : Set.range (fun p : {i : Fin g // shift i = μ} => b p.1) = b '' idxμ := by
      ext x; simp [idxμ]
    rw [← hrange, finrank_span_eq_card hli, Nat.card_eq_fintype_card]
  -- Step 7: Simple shift uniqueness and linear separation.
  have hsimple : ∀ i : Fin g, Module.finrank ℂ (Module.End.eigenspace W (shift i : ℂ)) = 1 →
      (∀ u : S, ‖u‖ = 1 → W u = (shift i : ℂ) • u →
        ∃ c : ℂ, ‖c‖ = 1 ∧ u = c • b i) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
        ∀ j : Fin g, j ≠ i → shift j ≠ shift i ∧
          ∀ t : ℝ, 0 < |t| → |t| < δ →
            |shift i - shift j| / 2 * |t| ≤ |energy i t - energy j t| ∧
            energy i t ≠ energy j t := by
    intro i hdim1
    have hcard1 : Nat.card {k : Fin g // shift k = shift i} = 1 := by
      rw [← hdim_eig (shift i)]; exact hdim1
    have huniq_idx : ∀ j : Fin g, shift j = shift i → j = i := by
      intro j hj
      have hsub : Subsingleton {k : Fin g // shift k = shift i} :=
        Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact congrArg Subtype.val (Subsingleton.elim (⟨j, hj⟩ : {k // shift k = shift i}) ⟨i, rfl⟩)
    constructor
    · intro u hu_norm hu_eig
      have hu_eq : u = inner ℂ (b i) u • b i := by
        have hsum : ∑ j : Fin g, inner ℂ (b j) u • b j = u := b.sum_repr' u
        rw [Finset.sum_eq_single i] at hsum
        · exact hsum.symm
        · intro j _ hji
          have hj_ne : shift j ≠ shift i := fun h => hji (huniq_idx j h)
          have hcoeff : inner ℂ (b j) u = 0 := by
            have h1 : (shift j : ℂ) * inner ℂ (b j) u = (shift i : ℂ) * inner ℂ (b j) u := by
              have hsym := hW_sym (b j) u
              rw [hW_b j, hu_eig, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym
              exact hsym
            have hne : (shift j : ℂ) - (shift i : ℂ) ≠ 0 := by
              intro h0; exact hj_ne (by exact_mod_cast sub_eq_zero.mp h0)
            exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left hne
          rw [hcoeff, zero_smul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      refine ⟨inner ℂ (b i) u, ?_, hu_eq⟩
      have h1 := congrArg norm hu_eq
      rw [hu_norm, norm_smul, b.orthonormal.1 i, mul_one] at h1
      exact h1.symm
    · -- For each `j ≠ i`, get `δ_j > 0` from the `O(t^2)` bound.
      have hper_j : ∀ j : Fin g, j ≠ i →
          ∃ δj : ℝ, 0 < δj ∧ δj ≤ ε ∧
            ∀ t : ℝ, 0 < |t| → |t| < δj →
              |shift i - shift j| / 2 * |t| ≤ |energy i t - energy j t| ∧
              energy i t ≠ energy j t := by
        intro j hji
        have hne_s : shift i - shift j ≠ 0 :=
          sub_ne_zero.mpr fun h => hji (huniq_idx j h.symm)
        have hgap_pos : 0 < |shift i - shift j| := abs_pos.mpr hne_s
        have hO_i : (fun t : ℝ => energy i t - (E₀ + t * shift i)) =O[𝓝 0]
            (fun t : ℝ => t ^ 2) := by
          have h := analyticOnNhd_taylor_two_isBigO hε_pos (hφ₀_ana (σ i)).1
          simpa only [energy, shift, Function.comp_apply, shift₀, henergy₀_0 (σ i)] using h
        have hO_j : (fun t : ℝ => energy j t - (E₀ + t * shift j)) =O[𝓝 0]
            (fun t : ℝ => t ^ 2) := by
          have h := analyticOnNhd_taylor_two_isBigO hε_pos (hφ₀_ana (σ j)).1
          simpa only [energy, shift, Function.comp_apply, shift₀, henergy₀_0 (σ j)] using h
        have hO_diff : (fun t : ℝ => (energy i t - energy j t) - t * (shift i - shift j)) =O[𝓝 0]
            (fun t : ℝ => t ^ 2) := by
          have h := hO_i.sub hO_j
          refine h.congr' (Filter.Eventually.of_forall fun t => by ring) Filter.EventuallyEq.rfl
        rw [Asymptotics.isBigO_iff] at hO_diff
        obtain ⟨C, hC⟩ := hO_diff
        rw [Metric.eventually_nhds_iff] at hC
        obtain ⟨ρ, hρ_pos, hρ⟩ := hC
        let C' : ℝ := max C 1
        have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        let δj : ℝ := min (min ε ρ) (|shift i - shift j| / (2 * C'))
        have hδj_pos : 0 < δj :=
          lt_min (lt_min hε_pos hρ_pos) (div_pos hgap_pos (by positivity))
        refine ⟨δj, hδj_pos, le_trans (min_le_left _ _) (min_le_left _ _), fun t ht_pos ht_lt => ?_⟩
        have ht_ρ : dist t 0 < ρ := by
          rw [Real.dist_eq, sub_zero]
          exact lt_of_lt_of_le ht_lt (le_trans (min_le_left _ _) (min_le_right _ _))
        have hrem := hρ ht_ρ
        simp only [Real.norm_eq_abs, abs_pow] at hrem
        have hC_le : C ≤ C' := le_max_left _ _
        have hrem_bd : |(energy i t - energy j t) - t * (shift i - shift j)| ≤
            |shift i - shift j| / 2 * |t| := by
          have ht_bd : |t| ≤ |shift i - shift j| / (2 * C') :=
            (lt_of_lt_of_le ht_lt (min_le_right _ _)).le
          calc |(energy i t - energy j t) - t * (shift i - shift j)|
              ≤ C * |t| ^ 2 := hrem
            _ ≤ C' * |t| ^ 2 := mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)
            _ = (C' * |t|) * |t| := by ring
            _ ≤ (|shift i - shift j| / 2) * |t| := by
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg t)
                have := mul_le_mul_of_nonneg_left ht_bd hC'_pos.le
                have hC'_ne : C' ≠ 0 := hC'_pos.ne'
                field_simp at this ⊢
                linarith
        have htri : |t * (shift i - shift j)| - |energy i t - energy j t| ≤
            |(energy i t - energy j t) - t * (shift i - shift j)| := by
          have h1 := abs_sub_abs_le_abs_sub (t * (shift i - shift j)) (energy i t - energy j t)
          rw [abs_sub_comm (t * (shift i - shift j))] at h1
          exact h1
        rw [abs_mul, mul_comm |t|] at htri
        have hlow : |shift i - shift j| / 2 * |t| ≤ |energy i t - energy j t| := by linarith
        refine ⟨hlow, fun heq => ?_⟩
        rw [heq, sub_self, abs_zero] at hlow
        have : 0 < |shift i - shift j| / 2 * |t| := mul_pos (half_pos hgap_pos) ht_pos
        linarith
      let others : Finset (Fin g) := Finset.univ.erase i
      by_cases hne : others.Nonempty
      · choose δfun hδfun using fun (j : {j : Fin g // j ≠ i}) => hper_j j.1 j.2
        let δ : ℝ := others.inf' hne fun j =>
          if h : j ≠ i then δfun ⟨j, h⟩ else ε
        have hδ_pos : 0 < δ := by
          rw [Finset.lt_inf'_iff]
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          split_ifs
          exact (hδfun ⟨j, hji⟩).1
        have hδ_le : δ ≤ ε := by
          obtain ⟨j₀, hj₀⟩ := hne
          have hji : j₀ ≠ i := (Finset.mem_erase.mp hj₀).1
          have h1 : δ ≤ if h : j₀ ≠ i then δfun ⟨j₀, h⟩ else ε := Finset.inf'_le _ hj₀
          split_ifs at h1
          exact le_trans h1 (hδfun ⟨j₀, hji⟩).2.1
        refine ⟨δ, hδ_pos, hδ_le, fun j hji => ⟨fun h => hji (huniq_idx j h),
          fun t ht_pos ht_lt => ?_⟩⟩
        have hj_mem : j ∈ others := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        have hδ_lej : δ ≤ δfun ⟨j, hji⟩ := by
          have h1 : δ ≤ if h : j ≠ i then δfun ⟨j, h⟩ else ε := Finset.inf'_le _ hj_mem
          split_ifs at h1
          exact h1
        exact (hδfun ⟨j, hji⟩).2.2 t ht_pos (lt_of_lt_of_le ht_lt hδ_lej)
      · refine ⟨ε, hε_pos, le_rfl, fun j hji =>
          absurd ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩ hne⟩
  -- Step 8: Secular determinant in any orthonormal basis `φ` of `S`.
  have hdet : ∀ (φ : OrthonormalBasis (Fin g) ℂ S) (z : ℂ),
      Matrix.det (fun a c : Fin g =>
        inner ℂ (φ a : ℋ) (V (φ c : ℋ)) - (if a = c then z else 0)) =
        ∏ i : Fin g, ((shift i : ℂ) - z) := by
    intro φ z
    let T : Module.End ℂ S := W - z • LinearMap.id
    have hmat_φ : LinearMap.toMatrix φ.toBasis φ.toBasis T =
        fun a c : Fin g => inner ℂ (φ a : ℋ) (V (φ c : ℋ)) - (if a = c then z else 0) := by
      ext a c
      rw [LinearMap.toMatrix_apply, φ.coe_toBasis, φ.coe_toBasis_repr_apply, φ.repr_apply_apply]
      simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right,
        inner_smul_right, orthonormal_iff_ite.mp φ.orthonormal a c, mul_ite, mul_one, mul_zero]
      have hW_in : inner ℂ (φ a) (W (φ c)) = inner ℂ (φ a : ℋ) (V (φ c : ℋ)) := by
        change inner ℂ (φ a) (P₀ (V (φ c : ℋ))) = _
        rw [← inner_conj_symm, hP0_inner (V (φ c : ℋ)) (φ a), inner_conj_symm]
      rw [hW_in]
    have hmat_b : LinearMap.toMatrix b.toBasis b.toBasis T =
        Matrix.diagonal (fun i : Fin g => (shift i : ℂ) - z) := by
      ext a c
      rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply,
        Matrix.diagonal_apply]
      simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hW_b c,
        ← sub_smul, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal a c, mul_ite, mul_one,
        mul_zero]
      split_ifs with h <;> simp [h]
    rw [← hmat_φ, LinearMap.det_toMatrix, ← LinearMap.det_toMatrix b.toBasis T, hmat_b,
      Matrix.det_diagonal]
  -- Assemble all conclusions.
  refine ⟨shift, b, energy, ψ, ε, hε_pos, hshift_mono, hdim_eig, hW_b,
    fun i => ⟨(hφ₀_ana (σ i)).1, hψ₀_ana (σ i)⟩,
    fun t ht => ?_,
    fun i => ⟨henergy₀_0 (σ i), by simp only [ψ, hψ₀_0 (σ i), hb_apply i], ?_⟩,
    hsimple, hdet⟩
  · have ht_mem : t ∈ Set.Ioo (-ε) ε := abs_lt.mp ht
    obtain ⟨hψ_on, hψ_eig⟩ := hψ₀_ev t ht_mem
    exact ⟨hψ_on.comp σ σ.injective, fun i => hψ_eig (σ i)⟩
  · have h := analyticOnNhd_taylor_two_isBigO hε_pos (hφ₀_ana (σ i)).1
    simpa only [energy, shift, Function.comp_apply, shift₀, henergy₀_0 (σ i)] using h

end MainTheorem

end WantedExt.Physics
