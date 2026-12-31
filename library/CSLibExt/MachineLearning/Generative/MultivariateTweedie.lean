/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Generative.ScoreDiffusion
public import MathlibExt.Probability.Distributions.GaussianDensity
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multivariate Tweedie formula for general priors

## i. Overview

For a Borel probability law `q₀` on `ℝᵈ` (`d ≥ 1`) with finite first moment and noise scale
`σ > 0`, let `X ∼ q₀`, let `Z` be an independent centered Gaussian with positive definite
covariance `C`, and let `Y = X + σ Z`. This module proves that the marginal density `q(y)` of
`Y` is the convolution integral of the Gaussian density with covariance `σ² C` against `q₀`,
that `q` is smooth and strictly positive, that the scalar and vector posterior integrands are
integrable for every `y`, that the explicit Bayes posterior mean equals the conditional
expectation almost everywhere after composition with `Y`, and that the multivariate Tweedie
identity `E[X | Y = y] = y + σ² C ∇ log q(y)` holds everywhere for this Bayes version (and
specializes to `y + σ² ∇ log q(y)` when `C = I`).

The hypothesis `_hd : 0 < d` records the positive-dimension setting of the statement; the proof
itself holds in dimension zero as well, where the space is a single point.

## ii. Key results

- `multivariateTweedie`: smoothness, strict positivity, integrability, marginal density,
  almost-everywhere conditional expectation identification, and everywhere Tweedie score formula
  for both isotropic (`C = I`) and general positive definite covariance `C`.

## iii. Table of contents

- A. Gaussian kernel regularity and uniform derivative bounds
- B. Marginal law and conditional expectation helpers
- C. Main theorem

## iv. References

- [M. Raphan and E. P. Simoncelli, *Least Squares Estimation Without Priors or Supervision*
  (§2, (2.1)–(2.4); Table 1, p. 392; §6.1.2, (6.6))][raphan2011least] (not read; unverified).
- [A. Dytso, H. V. Poor and S. Shamai (Shitz), *Conditional Mean Estimation in Gaussian Noise:
  A Meta Derivative Identity With Applications* (§I, (1)–(3); §II, (16) and the discussion
  following it)][dytso2023conditional] (not read; unverified).
- [L. D. Brown, *Admissible Estimators, Recurrent Diffusions, and Insoluble Boundary Value
  Problems* (§2)][brown1971admissible] (not read; unverified).
- [B. Efron, *Tweedie's Formula and Selection Bias* (author's manuscript, §2, (2.8),
  p. 4)][efron2011tweedieManuscript] (not read; unverified).
- [B. Efron, *Tweedie's Formula and Selection Bias* (§2)][efron2011tweedie]
  (not read; unverified).
-/

@[expose] public section

namespace WantedExt.ComputerScience

open Cslib.MachineLearning.ScoreDiffusion (logDensityScore)
open MetaMathlibExt (multivariateGaussianPDFReal multivariateGaussian_eq_withDensity)
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal ContDiff RealInnerProductSpace

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "Cov" => Matrix (Fin d) (Fin d) ℝ

/-! ## A. Gaussian kernel regularity and uniform derivative bounds -/

private lemma pow_mul_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ n * Real.exp (-a * t ^ 2) ≤ (2 : ℝ) ^ n * (2 + (n.factorial : ℝ) / a ^ n) := by
  have h1 : (1 + t) ^ n ≤ (2 : ℝ) ^ n * (1 + t ^ n) := by
    by_cases hle : t ≤ 1
    · have : 1 + t ≤ 2 := by linarith
      calc (1 + t) ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by linarith) this n
        _ ≤ (2 : ℝ) ^ n * (1 + t ^ n) := by
          nlinarith [pow_nonneg ht n, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
    · have hgt : 1 ≤ t := le_of_not_ge hle
      have : 1 + t ≤ 2 * t := by linarith
      calc (1 + t) ^ n ≤ (2 * t) ^ n := pow_le_pow_left₀ (by linarith) this n
        _ = (2 : ℝ) ^ n * t ^ n := mul_pow 2 t n
        _ ≤ (2 : ℝ) ^ n * (1 + t ^ n) := by
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
  have h2 : t ^ n ≤ 1 + t ^ (2 * n) := by
    by_cases hle : t ≤ 1
    · have : t ^ n ≤ 1 := pow_le_one₀ ht hle
      nlinarith [pow_nonneg ht (2 * n)]
    · have hgt : 1 ≤ t := le_of_not_ge hle
      have : t ^ n ≤ t ^ (2 * n) := pow_le_pow_right₀ hgt (by omega)
      linarith
  have h3 : t ^ (2 * n) * Real.exp (-a * t ^ 2) ≤ (n.factorial : ℝ) / a ^ n := by
    have hfac : (a * t ^ 2) ^ n / (n.factorial : ℝ) ≤ Real.exp (a * t ^ 2) :=
      Real.pow_div_factorial_le_exp (a * t ^ 2) (by positivity) n
    have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have han_pos : 0 < a ^ n := pow_pos ha n
    have hmul : (a * t ^ 2) ^ n ≤ (n.factorial : ℝ) * Real.exp (a * t ^ 2) := by
      have := (div_le_iff₀ hfac_pos).mp hfac; linarith
    have heq : (a * t ^ 2) ^ n = a ^ n * t ^ (2 * n) := by
      rw [mul_pow, ← pow_mul]
    rw [heq] at hmul
    have hstep : t ^ (2 * n) ≤ ((n.factorial : ℝ) / a ^ n) * Real.exp (a * t ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ han_pos]; linarith
    calc t ^ (2 * n) * Real.exp (-a * t ^ 2)
        ≤ ((n.factorial : ℝ) / a ^ n) * Real.exp (a * t ^ 2) * Real.exp (-a * t ^ 2) :=
          mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le
      _ = (n.factorial : ℝ) / a ^ n := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
  have hexp_le : Real.exp (-a * t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc (1 + t) ^ n * Real.exp (-a * t ^ 2)
      ≤ ((2 : ℝ) ^ n * (1 + t ^ n)) * Real.exp (-a * t ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (2 : ℝ) ^ n * (Real.exp (-a * t ^ 2) + t ^ n * Real.exp (-a * t ^ 2)) := by ring
    _ ≤ (2 : ℝ) ^ n * (1 + (1 + t ^ (2 * n)) * Real.exp (-a * t ^ 2)) := by
        gcongr
    _ = (2 : ℝ) ^ n * (1 + Real.exp (-a * t ^ 2) + t ^ (2 * n) * Real.exp (-a * t ^ 2)) := by
        ring
    _ ≤ (2 : ℝ) ^ n * (2 + (n.factorial : ℝ) / a ^ n) := by
        gcongr; linarith

private lemma exists_coercive_posDef {S : Cov} (hS : S.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧
      ∀ u : V, lam * ‖u‖ ^ 2 ≤ ⟪u, toEuclideanCLM (𝕜 := ℝ) S u⟫ := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, one_pos, fun u => ?_⟩
    have hu : u = 0 := Subsingleton.elim _ _
    simp [hu]
  · have hpos : 0 < d := Nat.pos_of_ne_zero hd
    let e0 : V := EuclideanSpace.single ⟨0, hpos⟩ 1
    have he0 : e0 ∈ Metric.sphere (0 : V) 1 := by
      simp [e0]
    have hcont : Continuous fun u : V => ⟪u, toEuclideanCLM (𝕜 := ℝ) S u⟫ := by
      fun_prop
    obtain ⟨u0, hu0, hmin⟩ :=
      (isCompact_sphere (0 : V) 1).exists_isMinOn ⟨e0, he0⟩ hcont.continuousOn
    have hu0_ne : u0 ≠ 0 := by
      intro h; simp [h] at hu0
    have hlam_pos : 0 < ⟪u0, toEuclideanCLM (𝕜 := ℝ) S u0⟫ := by
      rw [inner_toEuclideanCLM]
      have hne : ofLp u0 ≠ 0 := fun h => hu0_ne (by ext i; exact congr_fun h i)
      simpa [star] using hS.dotProduct_mulVec_pos hne
    refine ⟨⟪u0, toEuclideanCLM (𝕜 := ℝ) S u0⟫, hlam_pos, fun u => ?_⟩
    by_cases hu : u = 0
    · simp [hu]
    · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hmem : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : V) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hnu.ne']
      have hle : ⟪u0, toEuclideanCLM (𝕜 := ℝ) S u0⟫ ≤
          ⟪‖u‖⁻¹ • u, toEuclideanCLM (𝕜 := ℝ) S (‖u‖⁻¹ • u)⟫ := hmin hmem
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖u‖)
      have hcancel :
          ‖u‖ ^ 2 *
            (‖u‖⁻¹ * (‖u‖⁻¹ * ⟪u, toEuclideanCLM (𝕜 := ℝ) S u⟫)) =
          ⟪u, toEuclideanCLM (𝕜 := ℝ) S u⟫ := by
        field_simp [hnu.ne']
      linarith

private lemma hasFDerivAt_gaussianKernel {S : Cov} (hS : S.PosDef) (u : V) :
    let A := toEuclideanCLM (𝕜 := ℝ) S⁻¹
    let B : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).comp A
    let g : V → ℝ := fun w => Real.exp (-(2⁻¹ : ℝ) * ⟪w, A w⟫)
    HasFDerivAt g (-(g u • B u)) u := by
  intro A B g
  have hsymm : ∀ v w : V, ⟪A v, w⟫ = ⟪v, A w⟫ := fun v w =>
    (isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian.inv) v w
  have hf : HasFDerivAt (fun w : V => w) (ContinuousLinearMap.id ℝ V) u := hasFDerivAt_id u
  have hg' : HasFDerivAt (fun w : V => A w) A u := A.hasFDerivAt
  have hq : HasFDerivAt (fun w : V => -(2⁻¹ : ℝ) * ⟪w, A w⟫) (-(B u)) u := by
    refine ((hf.inner ℝ hg').const_mul (-(2⁻¹ : ℝ))).congr_fderiv ?_
    ext h
    simp only [neg_apply, smul_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq,
      fderivInnerCLM_apply, smul_eq_mul, B, innerSL_apply_apply]
    rw [← hsymm u h, real_inner_comm h (A u)]
    ring
  refine (Real.hasDerivAt_exp _).comp_hasFDerivAt u hq |>.congr_fderiv ?_
  ext h
  simp [g]

private lemma norm_iteratedFDeriv_clm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V →L[ℝ] F) (k : ℕ) (u : V) :
    ‖iteratedFDeriv ℝ k L u‖ ≤ ‖L‖ * (1 + ‖u‖) := by
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    calc ‖L u‖ ≤ ‖L‖ * ‖u‖ := L.le_opNorm u
      _ ≤ ‖L‖ * (1 + ‖u‖) := by nlinarith [norm_nonneg L]
  | succ k =>
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_one, L.fderiv]
      nlinarith [norm_nonneg L, norm_nonneg u]
    | succ k =>
      have hf : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
      have hz : iteratedFDeriv ℝ (k + 2) L u = 0 := by
        rw [iteratedFDeriv_succ_eq_comp_right, hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
        rfl
      rw [hz, norm_zero]
      positivity

private lemma iteratedFDeriv_comp_sub_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) (x : V) (i : ℕ) (y : V) :
    iteratedFDeriv ℝ i (fun z => f (z - x)) y = iteratedFDeriv ℝ i f (y - x) := by
  induction i generalizing F f y with
  | zero => ext m; simp
  | succ i ih =>
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
    have hfd : fderiv ℝ (fun z => f (z - x)) = fun z => fderiv ℝ f (z - x) :=
      funext fun _ => fderiv_comp_sub x
    simp only [Function.comp_apply, hfd]
    rw [ih]

private lemma gaussianKernel_iteratedFDeriv_bound {S : Cov} (hS : S.PosDef) :
    let A := toEuclideanCLM (𝕜 := ℝ) S⁻¹
    let g : V → ℝ := fun w => Real.exp (-(2⁻¹ : ℝ) * ⟪w, A w⟫)
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : V, ‖iteratedFDeriv ℝ n g u‖ ≤ C * (1 + ‖u‖) ^ n * g u := by
  intro A g
  let B : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).comp A
  have hg_smooth : ContDiff ℝ ∞ g :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.inner ℝ A.contDiff))
  have hfderiv : fderiv ℝ g = fun u => -(g u • B u) :=
    funext fun u => (hasFDerivAt_gaussianKernel hS u).fderiv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨1, zero_le_one, fun u => ?_⟩
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, one_mul, mul_one]
      exact (abs_of_pos (Real.exp_pos _)).le
    | succ n =>
      choose C hC_nonneg hC_bound using fun j (hj : j ≤ n) => ih j (Nat.lt_succ_of_le hj)
      refine ⟨∑ j ∈ (Finset.range (n + 1)).attach,
        (n.choose j.1 : ℝ) * C j.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)) * ‖B‖,
        ?_, fun u => ?_⟩
      · refine Finset.sum_nonneg fun j _ => ?_
        have := hC_nonneg j.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2))
        positivity
      · rw [← norm_iteratedFDeriv_fderiv, hfderiv,
          show (fun u : V => -(g u • B u)) = -(fun u : V => g u • B u) from rfl,
          iteratedFDeriv_neg, Pi.neg_apply, norm_neg]
        have hle := norm_iteratedFDeriv_smul_le hg_smooth B.contDiff u (n := n) (by simp)
        refine hle.trans ?_
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_attach (Finset.range (n + 1))]
        refine Finset.sum_le_sum fun j _ => ?_
        have hj : j.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)
        have h1 := hC_bound j.1 hj u
        have h2 := norm_iteratedFDeriv_clm_le B (n - j.1) u
        have hpow : (1 + ‖u‖) ^ j.1 ≤ (1 + ‖u‖) ^ n :=
          pow_le_pow_right₀ (by linarith [norm_nonneg u]) hj
        have hgu : 0 ≤ g u := (Real.exp_pos _).le
        have hCj : 0 ≤ C j.1 hj := hC_nonneg j.1 hj
        calc (n.choose j.1 : ℝ) * ‖iteratedFDeriv ℝ j.1 g u‖ *
              ‖iteratedFDeriv ℝ (n - j.1) B u‖
            ≤ (n.choose j.1 : ℝ) * (C j.1 hj * (1 + ‖u‖) ^ j.1 * g u) *
                (‖B‖ * (1 + ‖u‖)) := by gcongr
          _ ≤ (n.choose j.1 : ℝ) * (C j.1 hj * (1 + ‖u‖) ^ n * g u) *
                (‖B‖ * (1 + ‖u‖)) := by gcongr
          _ = (n.choose j.1 : ℝ) * C j.1 hj * ‖B‖ * (1 + ‖u‖) ^ (n + 1) * g u := by
                ring

private lemma gaussianKernel_uniform_bound {S : Cov} (hS : S.PosDef) :
    let A := toEuclideanCLM (𝕜 := ℝ) S⁻¹
    let g : V → ℝ := fun w => Real.exp (-(2⁻¹ : ℝ) * ⟪w, A w⟫)
    ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ u : V, ‖iteratedFDeriv ℝ n g u‖ ≤ M := by
  intro A g n
  obtain ⟨lam, hlam, hcoerc⟩ := exists_coercive_posDef hS.inv
  obtain ⟨C, hC, hbound⟩ := gaussianKernel_iteratedFDeriv_bound hS n
  have ha : 0 < lam / 2 := by linarith
  refine ⟨C * ((2 : ℝ) ^ n * (2 + (n.factorial : ℝ) / (lam / 2) ^ n)),
    by positivity, fun u => ?_⟩
  have hgu : g u ≤ Real.exp (-(lam / 2) * ‖u‖ ^ 2) := by
    apply Real.exp_le_exp.mpr
    have := hcoerc u
    linarith
  have h1 := hbound u
  have h2 := pow_mul_exp_neg_mul_sq_le ha n (norm_nonneg u)
  calc ‖iteratedFDeriv ℝ n g u‖
      ≤ C * (1 + ‖u‖) ^ n * g u := h1
    _ ≤ C * (1 + ‖u‖) ^ n * Real.exp (-(lam / 2) * ‖u‖ ^ 2) := by gcongr
    _ = C * ((1 + ‖u‖) ^ n * Real.exp (-(lam / 2) * ‖u‖ ^ 2)) := by ring
    _ ≤ C * ((2 : ℝ) ^ n * (2 + (n.factorial : ℝ) / (lam / 2) ^ n)) := by gcongr

private lemma likelihood_eq_const_mul_kernel (σ : ℝ) {C : Cov} (x y : V) :
    let S := σ ^ 2 • C
    let A := toEuclideanCLM (𝕜 := ℝ) S⁻¹
    let c := ((√(2 * Real.pi)) ^ d)⁻¹ * (√S.det)⁻¹
    multivariateGaussianPDFReal x S y =
      c * Real.exp (-(2⁻¹ : ℝ) * ⟪y - x, A (y - x)⟫) := by
  intro S A c
  simp only [multivariateGaussianPDFReal, Fintype.card_fin, inner_toEuclideanCLM, S, A, c]
  ring_nf

private lemma likelihood_pos {σ : ℝ} (hσ : 0 < σ) {C : Cov} (hC : C.PosDef) (x y : V) :
    0 < multivariateGaussianPDFReal x (σ ^ 2 • C) y := by
  have hS : (σ ^ 2 • C).PosDef := hC.smul (sq_pos_of_pos hσ)
  rw [likelihood_eq_const_mul_kernel]
  have h1 : 0 < ((√(2 * Real.pi)) ^ d)⁻¹ := by positivity
  have h2 : 0 < (√(σ ^ 2 • C).det)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hS.det_pos)
  exact mul_pos (mul_pos h1 h2) (Real.exp_pos _)

private lemma likelihood_le_const {σ : ℝ} (hσ : 0 < σ) {C : Cov} (hC : C.PosDef) (x y : V) :
    multivariateGaussianPDFReal x (σ ^ 2 • C) y ≤
      ((√(2 * Real.pi)) ^ d)⁻¹ * (√(σ ^ 2 • C).det)⁻¹ := by
  have hS : (σ ^ 2 • C).PosDef := hC.smul (sq_pos_of_pos hσ)
  rw [likelihood_eq_const_mul_kernel]
  have hc : 0 ≤ ((√(2 * Real.pi)) ^ d)⁻¹ * (√(σ ^ 2 • C).det)⁻¹ := by positivity
  have hq : 0 ≤ ⟪y - x, toEuclideanCLM (𝕜 := ℝ) (σ ^ 2 • C)⁻¹ (y - x)⟫ := by
    rw [inner_toEuclideanCLM]
    have hnn := hS.inv.posSemidef.dotProduct_mulVec_nonneg (ofLp (y - x))
    change 0 ≤ ofLp (y - x) ⬝ᵥ (σ ^ 2 • C)⁻¹ *ᵥ ofLp (y - x)
    exact hnn
  have hexp :
      Real.exp (-(2⁻¹ : ℝ) *
        ⟪y - x, toEuclideanCLM (𝕜 := ℝ) (σ ^ 2 • C)⁻¹ (y - x)⟫) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  simpa using mul_le_mul_of_nonneg_left hexp hc

/-! ## B. Marginal law and conditional expectation helpers -/

private lemma map_observe_gaussian {σ : ℝ} (hσ : 0 < σ) {C : Cov} (hC : C.PosDef) (x : V) :
    (multivariateGaussian (0 : V) C).map (fun z : V => x + σ • z) =
      multivariateGaussian x (σ ^ 2 • C) := by
  have hS : (σ ^ 2 • C).PosDef := hC.smul (sq_pos_of_pos hσ)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hrewrite : (fun z : V => Complex.exp (↑⟪x + σ • z, t⟫ * Complex.I)) =
      fun z : V => Complex.exp (↑⟪t, x⟫ * Complex.I) *
        Complex.exp (↑⟪z, σ • t⟫ * Complex.I) := by
    funext z
    rw [← Complex.exp_add]
    congr 1
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x t]
    push_cast
    ring
  rw [hrewrite, integral_const_mul, ← charFun_apply,
    charFun_multivariateGaussian hC.posSemidef (σ • t),
    charFun_multivariateGaussian hS.posSemidef t, ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero,
    ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Matrix.smul_mulVec]
  push_cast
  ring

private lemma map_joint_observe {σ : ℝ} (hσ : 0 < σ) {C : Cov} (hC : C.PosDef)
    (q₀ : Measure V) [IsProbabilityMeasure q₀] :
    ((q₀.prod (multivariateGaussian (0 : V) C)).map fun xz : V × V => xz.1 + σ • xz.2) =
      (volume : Measure V).withDensity fun y =>
        ENNReal.ofReal (∫ x, multivariateGaussianPDFReal x (σ ^ 2 • C) y ∂q₀) := by
  have hS : (σ ^ 2 • C).PosDef := hC.smul (sq_pos_of_pos hσ)
  have hmeas_obs : Measurable (fun xz : V × V => xz.1 + σ • xz.2) := by fun_prop
  have hmeas_lik : Measurable (fun p : V × V =>
      ENNReal.ofReal (multivariateGaussianPDFReal p.1 (σ ^ 2 • C) p.2)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have : (fun p : V × V => multivariateGaussianPDFReal p.1 (σ ^ 2 • C) p.2) =
        fun p : V × V => ((√(2 * Real.pi)) ^ d)⁻¹ * (√(σ ^ 2 • C).det)⁻¹ *
          Real.exp (-(2⁻¹ : ℝ) *
            ⟪p.2 - p.1, toEuclideanCLM (𝕜 := ℝ) (σ ^ 2 • C)⁻¹ (p.2 - p.1)⟫) :=
      funext fun p => likelihood_eq_const_mul_kernel σ p.1 p.2
    rw [this]; fun_prop
  ext s hs
  rw [Measure.map_apply hmeas_obs hs,
    Measure.prod_apply (hmeas_obs hs),
    withDensity_apply _ hs]
  have hinner : ∀ x : V,
      multivariateGaussian (0 : V) C
        (Prod.mk x ⁻¹' ((fun xz : V × V => xz.1 + σ • xz.2) ⁻¹' s)) =
        ∫⁻ y in s,
          ENNReal.ofReal (multivariateGaussianPDFReal x (σ ^ 2 • C) y) ∂volume := by
    intro x
    have hpre : Prod.mk x ⁻¹' ((fun xz : V × V => xz.1 + σ • xz.2) ⁻¹' s) =
        (fun z : V => x + σ • z) ⁻¹' s := rfl
    rw [hpre, ← Measure.map_apply (by fun_prop) hs,
      map_observe_gaussian hσ hC x,
      multivariateGaussian_eq_withDensity x hS,
      withDensity_apply _ hs]
  simp_rw [hinner]
  rw [lintegral_lintegral_swap hmeas_lik.aemeasurable]
  refine setLIntegral_congr_fun hs (fun y _ => ?_)
  have hint : Integrable (fun x : V => multivariateGaussianPDFReal x (σ ^ 2 • C) y) q₀ := by
    refine Integrable.of_bound ?_
      (((√(2 * Real.pi)) ^ d)⁻¹ * (√(σ ^ 2 • C).det)⁻¹)
      (ae_of_all _ fun x => ?_)
    · have : (fun x : V => multivariateGaussianPDFReal x (σ ^ 2 • C) y) =
          fun x : V => ((√(2 * Real.pi)) ^ d)⁻¹ * (√(σ ^ 2 • C).det)⁻¹ *
            Real.exp (-(2⁻¹ : ℝ) *
              ⟪y - x, toEuclideanCLM (𝕜 := ℝ) (σ ^ 2 • C)⁻¹ (y - x)⟫) :=
        funext fun x => likelihood_eq_const_mul_kernel σ x y
      rw [this]; exact (by fun_prop : Continuous _).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (likelihood_pos hσ hC x y).le]
      exact likelihood_le_const hσ hC x y
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x => (likelihood_pos hσ hC x y).le)).symm

private lemma lintegral_likelihood_eq_one {σ : ℝ} (hσ : 0 < σ) {C : Cov} (hC : C.PosDef)
    (x : V) :
    ∫⁻ y : V,
      ENNReal.ofReal (multivariateGaussianPDFReal x (σ ^ 2 • C) y) ∂volume = 1 := by
  have hS : (σ ^ 2 • C).PosDef := hC.smul (sq_pos_of_pos hσ)
  have hprob : (multivariateGaussian x (σ ^ 2 • C)) Set.univ = 1 := measure_univ
  rw [multivariateGaussian_eq_withDensity x hS, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hprob
  exact hprob

/-! ## C. Main theorem -/

/-- **Multivariate Tweedie formula for general priors.** Let `q₀` be a Borel probability law on
`ℝᵈ` with finite first moment, with `d ≥ 1`, and let `σ > 0`. Take `X ∼ q₀` and an
independent centered Gaussian `Z` of covariance `Σ`, and observe `Y = X + σ Z`. For positive
definite `Σ`, the marginal density `q(y)` of `Y` is the integral of the Gaussian density of mean
`x` and covariance `σ² Σ` against `q₀(dx)`. It is strictly positive and smooth. Both the scalar
marginal integrand and the vector numerator integrand are integrable for every `y`.

The canonical Bayes posterior mean at `y` is the integral of `x` weighted by the same Gaussian
density, divided by `q(y)`. It represents the conditional expectation almost everywhere after
composition with `Y`. For every `y`, the Bayes mean equals `y + σ² Σ ∇ log q(y)`, with
`logDensityScore` as the spatial score. For standard Gaussian noise (`Σ = I`), the formula
reads `y + σ² ∇ log q(y)`. The everywhere claim concerns the displayed Bayes version, not an
arbitrary representative of conditional expectation.

The hypothesis `_hd` records the page's positive dimension; the formula also makes sense in
dimension zero, where the vector space consists of a single point.

Source: The full statement here—for arbitrary Borel priors with finite first moment, smooth
positive marginal, pointwise integrability, explicit almost-everywhere identification with
conditional expectation, and everywhere Tweedie score formula—is **derived here**, building on
the related results in [M. Raphan and E. P. Simoncelli, *Least Squares Estimation Without Priors
or Supervision* (§2, (2.1)–(2.4); Table 1, p. 392; §6.1.2, (6.6))][raphan2011least]
(not read; unverified) for the scalar and vector Gaussian score formulas;
[A. Dytso, H. V. Poor and S. Shamai (Shitz), *Conditional Mean Estimation in Gaussian Noise:
A Meta Derivative Identity With Applications* (§I, (1)–(3); §II, (16) and the discussion
following it)][dytso2023conditional] (not read; unverified) for arbitrary input laws, positivity
of the density, and finiteness of the posterior first moment;
[L. D. Brown, *Admissible Estimators, Recurrent Diffusions, and Insoluble Boundary Value
Problems* (§2)][brown1971admissible] (not read; unverified) for unit covariance; and
[B. Efron, *Tweedie's Formula and Selection Bias* (author's manuscript, §2, (2.8),
p. 4)][efron2011tweedieManuscript] (not read; unverified) and [B. Efron, *Tweedie's Formula and
Selection Bias* (§2)][efron2011tweedie] (not read; unverified) for the scalar normal case. -/
public theorem multivariateTweedie (_hd : 0 < d) (σ : ℝ) (hσ : 0 < σ)
    (q₀ : Measure V) [IsProbabilityMeasure q₀] (hfirst : Integrable (fun x : V => x) q₀) :
    let likelihood (C : Cov) (x y : V) : ℝ := multivariateGaussianPDFReal x (σ ^ 2 • C) y
    let marginal (C : Cov) (y : V) : ℝ := ∫ x, likelihood C x y ∂q₀
    let joint (C : Cov) : Measure (V × V) := q₀.prod (multivariateGaussian (0 : V) C)
    let observe (xz : V × V) : V := xz.1 + σ • xz.2
    let posteriorMean (C : Cov) (y : V) : V :=
      (marginal C y)⁻¹ • ∫ x, likelihood C x y • x ∂q₀
    let isBayesVersion (C : Cov) : Prop :=
      ContDiff ℝ ∞ (marginal C) ∧
      (joint C).map observe =
        (volume : Measure V).withDensity (fun y => ENNReal.ofReal (marginal C y)) ∧
      (∀ y, 0 < marginal C y ∧ Integrable (fun x => likelihood C x y) q₀ ∧
        Integrable (fun x => likelihood C x y • x) q₀) ∧
      MeasureTheory.condExp (MeasurableSpace.comap observe inferInstance)
        (joint C) (Prod.fst : V × V → V) =ᵐ[joint C] (posteriorMean C ∘ observe)
    (isBayesVersion 1 ∧
      ∀ y, posteriorMean 1 y = y + σ ^ 2 • logDensityScore (marginal 1) y) ∧
    ∀ C : Cov, C.PosDef → isBayesVersion C ∧
      ∀ y, posteriorMean C y =
        y + σ ^ 2 • Matrix.toEuclideanLin C (logDensityScore (marginal C) y) := by
  intro likelihood marginal joint observe posteriorMean isBayesVersion
  have hmain : ∀ C : Cov, C.PosDef → isBayesVersion C ∧
      ∀ y, posteriorMean C y =
        y + σ ^ 2 • Matrix.toEuclideanLin C (logDensityScore (marginal C) y) := by
    intro C hC
    set S : Cov := σ ^ 2 • C
    have hS : S.PosDef := hC.smul (sq_pos_of_pos hσ)
    set A : V →L[ℝ] V := toEuclideanCLM (𝕜 := ℝ) S⁻¹
    set c : ℝ := ((√(2 * Real.pi)) ^ d)⁻¹ * (√S.det)⁻¹
    have hc_pos : 0 < c := by
      have h1 : 0 < ((√(2 * Real.pi)) ^ d)⁻¹ := by positivity
      have h2 : 0 < (√S.det)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hS.det_pos)
      exact mul_pos h1 h2
    set g : V → ℝ := fun w => Real.exp (-(2⁻¹ : ℝ) * ⟪w, A w⟫)
    have hlik_eq : ∀ x y : V, likelihood C x y = c * g (y - x) :=
      fun x y => likelihood_eq_const_mul_kernel σ x y
    have hg_smooth : ContDiff ℝ ∞ g :=
      Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.inner ℝ A.contDiff))
    have hlik_smooth : ∀ x : V, ContDiff ℝ ∞ (likelihood C x) := by
      intro x
      have : likelihood C x = fun y => c * g (y - x) := funext fun y => hlik_eq x y
      rw [this]
      exact contDiff_const.mul (hg_smooth.comp (contDiff_id.sub contDiff_const))
    have hlik_pos : ∀ x y : V, 0 < likelihood C x y := fun x y => likelihood_pos hσ hC x y
    have hlik_le : ∀ x y : V, likelihood C x y ≤ c := fun x y => likelihood_le_const hσ hC x y
    have hlik_cont : Continuous (fun p : V × V => likelihood C p.1 p.2) := by
      have : (fun p : V × V => likelihood C p.1 p.2) = fun p => c * g (p.2 - p.1) :=
        funext fun p => hlik_eq p.1 p.2
      rw [this]; fun_prop
    have hlik_meas : Measurable (fun p : V × V => likelihood C p.1 p.2) := hlik_cont.measurable
    -- Pointwise integrability and positivity
    have hpt : ∀ y : V, 0 < marginal C y ∧ Integrable (fun x => likelihood C x y) q₀ ∧
        Integrable (fun x => likelihood C x y • x) q₀ := by
      intro y
      have hint1 : Integrable (fun x => likelihood C x y) q₀ :=
        Integrable.of_bound
          ((hlik_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable) c
          (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg (hlik_pos x y).le]; exact hlik_le x y)
      have hint2 : Integrable (fun x => likelihood C x y • x) q₀ := by
        refine (hfirst.norm.const_mul c).mono' ?_ (ae_of_all _ fun x => ?_)
        · exact ((hlik_cont.comp (continuous_id.prodMk continuous_const)).smul continuous_id)
            |>.aestronglyMeasurable
        · rw [norm_smul, Real.norm_of_nonneg (hlik_pos x y).le]
          exact mul_le_mul_of_nonneg_right (hlik_le x y) (norm_nonneg x)
      have hpos : 0 < marginal C y := by
        rw [show marginal C y = ∫ x, likelihood C x y ∂q₀ from rfl,
          integral_pos_iff_support_of_nonneg (fun x => (hlik_pos x y).le) hint1]
        have hsupp : Function.support (fun x => likelihood C x y) = Set.univ := by
          ext x; simp [(hlik_pos x y).ne']
        rw [hsupp, measure_univ]
        exact zero_lt_one
      exact ⟨hpos, hint1, hint2⟩
    -- Smoothness of marginal via uniform derivative bounds on Gaussian kernel
    have hM_exists :
        ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ u : V, ‖iteratedFDeriv ℝ i g u‖ ≤ M :=
      gaussianKernel_uniform_bound hS
    choose M hM_nonneg hM_bound using hM_exists
    let pser : V → V → FormalMultilinearSeries ℝ V ℝ :=
      fun y x => ftaylorSeries ℝ (likelihood C x) y
    have hftaylor : HasFTaylorSeriesUpToOn ∞ (marginal C)
        (fun y i => ∫ x, pser y x i ∂q₀) Set.univ := by
      refine hasFTaylorSeriesUpToOn_integral_of_le_bound isOpen_univ
        (bound := fun i _ => c * M i) ?_ ?_ ?_ ?_
      · intro y _ i _
        have hpeq : ∀ x : V, pser y x i = c • iteratedFDeriv ℝ i g (y - x) := by
          intro x
          dsimp only [pser, ftaylorSeries]
          rw [show likelihood C x = fun z => c • g (z - x) from funext fun z => hlik_eq x z,
            iteratedFDeriv_const_smul_apply' (f := fun z => g (z - x))
              ((hg_smooth.comp (contDiff_id.sub contDiff_const)).of_le (by simp) |>.contDiffAt),
            iteratedFDeriv_comp_sub_eq]
        simp_rw [hpeq]
        have hcont_i : Continuous (fun u : V => iteratedFDeriv ℝ i g u) :=
          hg_smooth.continuous_iteratedFDeriv (by simp)
        have hcont_x : Continuous (fun x : V => c • iteratedFDeriv ℝ i g (y - x)) := by
          change Continuous ((fun _ : V => c) •
            ((fun u : V => iteratedFDeriv ℝ i g u) ∘ (fun x : V => y - x)))
          exact continuous_const.smul (hcont_i.comp (continuous_const.sub continuous_id))
        exact hcont_x.aestronglyMeasurable
      · refine ae_of_all _ fun x y _ i _ => ?_
        have hpeq : pser y x i = c • iteratedFDeriv ℝ i g (y - x) := by
          dsimp only [pser, ftaylorSeries]
          rw [show likelihood C x = fun z => c • g (z - x) from funext fun z => hlik_eq x z,
            iteratedFDeriv_const_smul_apply' (f := fun z => g (z - x))
              ((hg_smooth.comp (contDiff_id.sub contDiff_const)).of_le (by simp) |>.contDiffAt),
            iteratedFDeriv_comp_sub_eq]
        rw [hpeq, norm_smul, Real.norm_of_nonneg hc_pos.le]
        exact mul_le_mul_of_nonneg_left (hM_bound i (y - x)) hc_pos.le
      · intro i _
        exact integrable_const _
      · refine ae_of_all _ fun x => ?_
        have hft := (hlik_smooth x).contDiffOn (s := Set.univ) |>.ftaylorSeriesWithin
          uniqueDiffOn_univ
        rwa [ftaylorSeriesWithin_univ] at hft
    have hmarginal_smooth : ContDiff ℝ ∞ (marginal C) :=
      contDiffOn_univ.mp hftaylor.contDiffOn
    -- Marginal law
    have hmap : (joint C).map observe =
        (volume : Measure V).withDensity (fun y => ENNReal.ofReal (marginal C y)) :=
      map_joint_observe hσ hC q₀
    -- Continuity and integrability of the Bayes posterior mean
    have hnum_cont : Continuous (fun y : V => ∫ x, likelihood C x y • x ∂q₀) := by
      refine continuous_of_dominated (bound := fun x : V => c * ‖x‖) ?_ ?_ ?_ ?_
      · intro y
        exact ((hlik_cont.comp (continuous_id.prodMk continuous_const)).smul continuous_id)
          |>.aestronglyMeasurable
      · intro y
        refine ae_of_all _ fun x => ?_
        rw [norm_smul, Real.norm_of_nonneg (hlik_pos x y).le]
        exact mul_le_mul_of_nonneg_right (hlik_le x y) (norm_nonneg x)
      · exact hfirst.norm.const_mul c
      · refine ae_of_all _ fun x => ?_
        exact ((hlik_cont.comp (continuous_const.prodMk continuous_id)).smul continuous_const)
    have hpost_cont : Continuous (posteriorMean C) :=
      ((hmarginal_smooth.continuous.inv₀ fun y => (hpt y).1.ne').smul hnum_cont)
    -- Product integrability of likelihood C x y * ‖x‖
    have hprod_enorm_lt :
        ∫⁻ x : V, ∫⁻ y : V,
          ENNReal.ofReal (likelihood C x y) * ‖x‖ₑ ∂volume ∂q₀ < ⊤ := by
      have h1 : ∀ x : V,
          ∫⁻ y : V, ENNReal.ofReal (likelihood C x y) * ‖x‖ₑ ∂volume = ‖x‖ₑ := by
        intro x
        rw [lintegral_mul_const (f := fun y : V => ENNReal.ofReal (likelihood C x y)) _
          (ENNReal.measurable_ofReal.comp
            (hlik_cont.comp (continuous_const.prodMk continuous_id)).measurable),
          lintegral_likelihood_eq_one hσ hC x, one_mul]
      simp_rw [h1]
      exact hfirst.hasFiniteIntegral
    have hpost_int_map : Integrable (posteriorMean C) ((joint C).map observe) := by
      rw [hmap]
      refine ⟨hpost_cont.aestronglyMeasurable, ?_⟩
      change ∫⁻ y : V, ‖posteriorMean C y‖ₑ ∂
        ((volume : Measure V).withDensity fun y => ENNReal.ofReal (marginal C y)) < ⊤
      rw [lintegral_withDensity_eq_lintegral_mul
        (f := fun y : V => ENNReal.ofReal (marginal C y))
        (g := fun y : V => ‖posteriorMean C y‖ₑ) _
        (ENNReal.measurable_ofReal.comp hmarginal_smooth.continuous.measurable)
        hpost_cont.eNorm.measurable]
      have hle : ∀ y : V,
          ENNReal.ofReal (marginal C y) * ‖posteriorMean C y‖ₑ ≤
            ∫⁻ x : V, ENNReal.ofReal (likelihood C x y) * ‖x‖ₑ ∂q₀ := by
        intro y
        have hmy : 0 < marginal C y := (hpt y).1
        calc ENNReal.ofReal (marginal C y) *
              ‖(marginal C y)⁻¹ • ∫ x, likelihood C x y • x ∂q₀‖ₑ
            = ENNReal.ofReal (marginal C y) *
                (ENNReal.ofReal (marginal C y)⁻¹ *
                  ‖∫ x, likelihood C x y • x ∂q₀‖ₑ) := by
                  rw [eNorm_smul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hmy.le)]
          _ = (ENNReal.ofReal (marginal C y) * ENNReal.ofReal (marginal C y)⁻¹) *
                ‖∫ x, likelihood C x y • x ∂q₀‖ₑ := by ring
          _ = ‖∫ x, likelihood C x y • x ∂q₀‖ₑ := by
                rw [← ENNReal.ofReal_mul hmy.le, mul_inv_cancel₀ hmy.ne',
                  ENNReal.ofReal_one, one_mul]
          _ ≤ ∫⁻ x : V, ‖likelihood C x y • x‖ₑ ∂q₀ :=
                eNorm_integral_le_lintegral_eNorm _
          _ = ∫⁻ x : V, ENNReal.ofReal (likelihood C x y) * ‖x‖ₑ ∂q₀ := by
                congr 1; funext x
                rw [eNorm_smul, Real.eNorm_eq_ofReal (hlik_pos x y).le]
      calc ∫⁻ y : V, ENNReal.ofReal (marginal C y) * ‖posteriorMean C y‖ₑ ∂volume
          ≤ ∫⁻ y : V, ∫⁻ x : V,
              ENNReal.ofReal (likelihood C x y) * ‖x‖ₑ ∂q₀ ∂volume :=
            lintegral_mono hle
        _ = ∫⁻ x : V, ∫⁻ y : V,
              ENNReal.ofReal (likelihood C x y) * ‖x‖ₑ ∂volume ∂q₀ :=
            (lintegral_lintegral_swap
              (f := fun x y : V => ENNReal.ofReal (likelihood C x y) * ‖x‖ₑ)
              ((ENNReal.measurable_ofReal.comp hlik_meas).mul
                (measurable_fst.eNorm)).aemeasurable).symm
        _ < ⊤ := hprod_enorm_lt
    -- Conditional expectation identity
    have hobs_meas : Measurable observe := by fun_prop
    have hcond : MeasureTheory.condExp (MeasurableSpace.comap observe inferInstance)
        (joint C) (Prod.fst : V × V → V) =ᵐ[joint C] (posteriorMean C ∘ observe) := by
      have hm : MeasurableSpace.comap observe inferInstance ≤
          (inferInstance : MeasurableSpace (V × V)) := hobs_meas.comap_le
      have hfst_int : Integrable (Prod.fst : V × V → V) (joint C) := by
        exact (measurePreserving_fst (μ := q₀) (ν := multivariateGaussian (0 : V) C))
          |>.integrable_comp_of_integrable hfirst
      have hpost_comp_int : Integrable (posteriorMean C ∘ observe) (joint C) :=
        hpost_int_map.comp_measurable hobs_meas
      have hpost_sm : StronglyMeasurable[MeasurableSpace.comap observe inferInstance]
          (posteriorMean C ∘ observe) :=
        hpost_cont.measurable.stronglyMeasurable.comp_measurable
          (measurable_iff_comap_le.mpr le_rfl)
      refine (ae_eq_condExp_of_forall_setIntegral_eq hm hfst_int
        (fun s _ _ => hpost_comp_int.integrableOn) ?_ hpost_sm.aestronglyMeasurable).symm
      rintro s ⟨B, hB, rfl⟩ _
      have hswap_int : Integrable (fun p : V × V => likelihood C p.1 p.2 • p.1)
          (q₀.prod (volume.restrict B)) := by
        refine ⟨(hlik_cont.smul continuous_fst).aestronglyMeasurable, ?_⟩
        change ∫⁻ p : V × V, ‖likelihood C p.1 p.2 • p.1‖ₑ
          ∂(q₀.prod (volume.restrict B)) < ⊤
        rw [lintegral_prod (fun p : V × V => ‖likelihood C p.1 p.2 • p.1‖ₑ)
          ((hlik_cont.smul continuous_fst).eNorm.measurable.aemeasurable)]
        calc ∫⁻ x : V, ∫⁻ y in B, ‖likelihood C x y • x‖ₑ ∂volume ∂q₀
            ≤ ∫⁻ x : V, ∫⁻ y : V,
                ENNReal.ofReal (likelihood C x y) * ‖x‖ₑ ∂volume ∂q₀ := by
                refine lintegral_mono fun x => ?_
                have : (fun y : V => ‖likelihood C x y • x‖ₑ) =
                    fun y : V => ENNReal.ofReal (likelihood C x y) * ‖x‖ₑ := by
                  funext y; rw [eNorm_smul, Real.eNorm_eq_ofReal (hlik_pos x y).le]
                rw [this]
                exact setLIntegral_le_lintegral _ _
          _ < ⊤ := hprod_enorm_lt
      have hrhs : ∫ p in observe ⁻¹' B, (posteriorMean C ∘ observe) p ∂(joint C) =
          ∫ x : V, ∫ y in B, likelihood C x y • x ∂volume ∂q₀ := by
        dsimp only [Function.comp_apply]
        rw [← setIntegral_map hB hpost_cont.aestronglyMeasurable hobs_meas.aemeasurable,
          hmap, restrict_withDensity hB,
          integral_withDensity_eq_integral_toReal_smul
            (f := fun y : V => ENNReal.ofReal (marginal C y))
            (ENNReal.measurable_ofReal.comp hmarginal_smooth.continuous.measurable)
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        have hsimpl : ∀ y : V, (ENNReal.ofReal (marginal C y)).toReal • posteriorMean C y =
            ∫ x, likelihood C x y • x ∂q₀ := by
          intro y
          have hmy : 0 < marginal C y := (hpt y).1
          rw [ENNReal.toReal_ofReal hmy.le, smul_smul, mul_inv_cancel₀ hmy.ne', one_smul]
        simp_rw [hsimpl]
        exact (integral_integral_swap hswap_int).symm
      have hlhs : ∫ p in observe ⁻¹' B, p.1 ∂(joint C) =
          ∫ x : V, ∫ y in B, likelihood C x y • x ∂volume ∂q₀ := by
        rw [← integral_indicator (hobs_meas hB),
          integral_prod _ (hfst_int.indicator (hobs_meas hB))]
        congr 1; funext x
        have hind : ∀ z : V, (observe ⁻¹' B).indicator (Prod.fst : V × V → V) (x, z) =
            ((fun z : V => x + σ • z) ⁻¹' B).indicator (fun _ => x) z := by
          intro z
          by_cases hz : x + σ • z ∈ B <;> simp [observe, Set.indicator, hz]
        simp_rw [hind]
        rw [integral_indicator ((by fun_prop : Measurable fun z : V => x + σ • z) hB),
          setIntegral_const,
          show (multivariateGaussian (0 : V) C).real ((fun z : V => x + σ • z) ⁻¹' B) =
            ((multivariateGaussian (0 : V) C).map (fun z : V => x + σ • z)).real B by
              simp only [Measure.real, Measure.map_apply
                (by fun_prop : Measurable fun z : V => x + σ • z) hB],
          map_observe_gaussian hσ hC x,
          multivariateGaussian_eq_withDensity x hS]
        have hreal : ((volume : Measure V).withDensity
            fun y => ENNReal.ofReal (multivariateGaussianPDFReal x S y)).real B =
            ∫ y in B, likelihood C x y ∂volume := by
          rw [Measure.real, withDensity_apply _ hB,
            ← ofReal_integral_eq_lintegral_ofReal
              (Integrable.integrableOn ?_) (ae_of_all _ fun y => (hlik_pos x y).le)]
          · exact ENNReal.toReal_ofReal (setIntegral_nonneg hB fun y _ => (hlik_pos x y).le)
          · have : Integrable (fun y : V => likelihood C x y) volume := by
              refine ⟨(hlik_cont.comp (continuous_const.prodMk continuous_id))
                |>.aestronglyMeasurable, ?_⟩
              have hlt : ∫⁻ y : V, ‖likelihood C x y‖ₑ ∂volume = 1 := by
                have : (fun y : V => ‖likelihood C x y‖ₑ) =
                    fun y : V => ENNReal.ofReal (likelihood C x y) := by
                  funext y; exact Real.eNorm_eq_ofReal (hlik_pos x y).le
                rw [this]; exact lintegral_likelihood_eq_one hσ hC x
              exact hlt.trans_lt ENNReal.one_lt_top
            exact this
        rw [hreal, ← integral_smul_const]
      rw [hlhs, hrhs]
    -- Tweedie score identity everywhere
    have hscore : ∀ y : V, posteriorMean C y =
        y + σ ^ 2 • Matrix.toEuclideanLin C (logDensityScore (marginal C) y) := by
      intro y
      let B : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).comp A
      have hfderiv_lik : ∀ x z : V,
          HasFDerivAt (likelihood C x) (likelihood C x z • B (x - z)) z := by
        intro x z
        rw [show likelihood C x = fun y => c * g (y - x) from funext fun y => hlik_eq x y]
        have hsub : HasFDerivAt (fun w : V => w - x) (ContinuousLinearMap.id ℝ V) z :=
          (hasFDerivAt_id z).sub_const x
        have hg' := (hasFDerivAt_gaussianKernel hS (z - x)).comp z hsub
        refine (hg'.const_mul c).congr_fderiv ?_
        ext h
        simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.coe_id', id_eq, neg_apply, sub_apply, smul_eq_mul,
          innerSL_apply_apply, g, A, B, map_sub, inner_sub_left, inner_sub_right]
        ring
      have hB_bound : ∀ x z : V,
          ‖likelihood C x z • B (x - z)‖ ≤ c * ‖B‖ * (‖x‖ + ‖z‖) := by
        intro x z
        rw [norm_smul, Real.norm_of_nonneg (hlik_pos x z).le]
        calc likelihood C x z * ‖B (x - z)‖
            ≤ c * (‖B‖ * ‖x - z‖) := by
                gcongr
                · exact hlik_le x z
                · exact B.le_opNorm (x - z)
          _ ≤ c * (‖B‖ * (‖x‖ + ‖z‖)) := by
                gcongr
                exact norm_sub_le x z
          _ = c * ‖B‖ * (‖x‖ + ‖z‖) := by ring
      have hfderiv_marg : HasFDerivAt (marginal C)
          (∫ x : V, likelihood C x y • B (x - y) ∂q₀) y := by
        refine hasFDerivAt_integral_of_dominated_of_fderiv_le
          (F := fun z x => likelihood C x z)
          (F' := fun z x => likelihood C x z • B (x - z))
          (s := Metric.ball y 1) (bound := fun x : V => c * ‖B‖ * (‖x‖ + (‖y‖ + 1)))
          (Metric.ball_mem_nhds y one_pos) ?_ (hpt y).2.1 ?_ ?_ ?_ ?_
        · refine Filter.Eventually.of_forall fun z => ?_
          exact (hlik_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        · exact ((hlik_cont.comp (continuous_id.prodMk continuous_const)).smul
            (B.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
        · refine ae_of_all _ fun x z hz => ?_
          have hzn : ‖z‖ ≤ ‖y‖ + 1 := by
            have := dist_eq_norm z y ▸ Metric.mem_ball.mp hz
            linarith [norm_sub_norm_le z y]
          calc ‖likelihood C x z • B (x - z)‖
              ≤ c * ‖B‖ * (‖x‖ + ‖z‖) := hB_bound x z
            _ ≤ c * ‖B‖ * (‖x‖ + (‖y‖ + 1)) := by gcongr
        · exact (hfirst.norm.add (integrable_const (‖y‖ + 1))).const_mul (c * ‖B‖)
        · refine ae_of_all _ fun x z _ => hfderiv_lik x z
      have hvec_int : Integrable (fun x : V => likelihood C x y • A (x - y)) q₀ := by
        refine ((hfirst.norm.add (integrable_const ‖y‖)).const_mul (c * ‖A‖)).mono' ?_ ?_
        · exact ((hlik_cont.comp (continuous_id.prodMk continuous_const)).smul
            (A.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
        · refine ae_of_all _ fun x => ?_
          rw [norm_smul, Real.norm_of_nonneg (hlik_pos x y).le]
          calc likelihood C x y * ‖A (x - y)‖
              ≤ c * (‖A‖ * ‖x - y‖) := by
                  gcongr
                  · exact hlik_le x y
                  · exact A.le_opNorm (x - y)
            _ ≤ c * (‖A‖ * (‖x‖ + ‖y‖)) := by gcongr; exact norm_sub_le x y
            _ = c * ‖A‖ * (‖x‖ + ‖y‖) := by ring
      have hgrad_marg : HasGradientAt (marginal C)
          (∫ x : V, likelihood C x y • A (x - y) ∂q₀) y := by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine hfderiv_marg.congr_fderiv ?_
        ext h
        rw [InnerProductSpace.toDual_apply_apply]
        have hLHS : (∫ x : V, likelihood C x y • B (x - y) ∂q₀) h =
            ∫ x : V, ⟪likelihood C x y • A (x - y), h⟫ ∂q₀ := by
          rw [ContinuousLinearMap.integral_apply]
          · congr 1; funext x
            simp [B, innerSL_apply_apply, real_inner_smul_left, inner_sub_left]
          · refine ((hfirst.norm.add (integrable_const ‖y‖)).const_mul
              (c * ‖B‖)).mono' ?_ ?_
            · exact ((hlik_cont.comp (continuous_id.prodMk continuous_const)).smul
                (B.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
            · exact ae_of_all _ fun x => hB_bound x y
        have hcomm : ∫ x : V, ⟪likelihood C x y • A (x - y), h⟫ ∂q₀ =
            ∫ x : V, (innerSL ℝ h) (likelihood C x y • A (x - y)) ∂q₀ := by
          congr 1; funext x
          simp [innerSL_apply_apply, real_inner_comm, real_inner_smul_right]
        rw [hLHS, hcomm, (innerSL ℝ h).integral_comp_comm hvec_int]
        simp [innerSL_apply_apply, real_inner_comm]
      have hgrad_log : logDensityScore (marginal C) y =
          (marginal C y)⁻¹ • ∫ x : V, likelihood C x y • A (x - y) ∂q₀ := by
        have hlog : HasGradientAt (fun z : V => Real.log (marginal C z))
            ((marginal C y)⁻¹ • ∫ x : V, likelihood C x y • A (x - y) ∂q₀) y := by
          rw [hasGradientAt_iff_hasFDerivAt]
          refine ((Real.hasDerivAt_log (hpt y).1.ne').comp_hasFDerivAt y
            (hasGradientAt_iff_hasFDerivAt.mp hgrad_marg)).congr_fderiv ?_
          ext h
          simp [InnerProductSpace.toDual_apply_apply]
        exact hlog.gradient
      have hint_A : ∫ x : V, likelihood C x y • A (x - y) ∂q₀ =
          A ((∫ x : V, likelihood C x y • x ∂q₀) - marginal C y • y) := by
        have h1 : (fun x : V => likelihood C x y • A (x - y)) =
            fun x : V => A (likelihood C x y • x - likelihood C x y • y) := by
          funext x; simp only [map_sub, map_smul, smul_sub]
        have hcommA := A.integral_comp_comm ((hpt y).2.2.sub ((hpt y).2.1.smul_const y))
        rw [h1]
        rw [show (∫ x : V, A (likelihood C x y • x - likelihood C x y • y) ∂q₀) =
            A (∫ x : V, (likelihood C x y • x - likelihood C x y • y) ∂q₀) from hcommA,
          integral_sub (hpt y).2.2 ((hpt y).2.1.smul_const y),
          integral_smul_const]
      have hCA : σ ^ 2 • Matrix.toEuclideanLin C (A (posteriorMean C y - y)) =
          posteriorMean C y - y := by
        have hmul : σ ^ 2 • (C * S⁻¹) = (1 : Cov) := by
          rw [← Matrix.smul_mul]
          exact Matrix.mul_nonsing_inv S hS.det_pos.ne'.isUnit
        change σ ^ 2 • toEuclideanCLM (𝕜 := ℝ) C (toEuclideanCLM (𝕜 := ℝ) S⁻¹ _) = _
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
          ← smul_apply, ← map_smul, hmul, map_one]
        rfl
      rw [hgrad_log, hint_A, map_smul]
      have hmy : 0 < marginal C y := (hpt y).1
      have hsub_eq : (marginal C y)⁻¹ •
          ((∫ x : V, likelihood C x y • x ∂q₀) - marginal C y • y) =
          posteriorMean C y - y := by
        simp [posteriorMean, smul_sub, smul_smul, inv_mul_cancel₀ hmy.ne']
      rw [← map_smul (Matrix.toEuclideanLin C), ← A.map_smul, hsub_eq, hCA, add_sub_cancel]
    exact ⟨⟨hmarginal_smooth, hmap, hpt, hcond⟩, hscore⟩
  refine ⟨?_, hmain⟩
  obtain ⟨hB, hsc⟩ := hmain 1 Matrix.PosDef.one
  refine ⟨hB, fun y => ?_⟩
  have h1 := hsc y
  have hid : Matrix.toEuclideanLin (1 : Cov) (logDensityScore (marginal 1) y) =
      logDensityScore (marginal 1) y := by
    change toEuclideanCLM (𝕜 := ℝ) (1 : Cov) _ = _
    simp
  rwa [hid] at h1

end WantedExt.ComputerScience
