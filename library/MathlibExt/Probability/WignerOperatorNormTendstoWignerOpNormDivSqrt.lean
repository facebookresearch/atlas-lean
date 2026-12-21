/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.IdentDistrib
public import MathlibExt.Probability.WignerOperatorNorm
public import MathlibExt.Probability.WignerOperatorNormOpNormConcentrationMedian

import MathlibExt.Probability.WignerOperatorNormBound
import MathlibExt.Analysis.WignerSemicircle

/-!
# Bai–Yin theorem

`tendsto_wigner_opNorm_div_sqrt` proves almost sure convergence of the normalized
Wigner operator norm to two.
-/

@[expose] public section

namespace MathlibExt.Probability.WignerOperatorNormWanted

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology
open MathlibExt.Analysis.WignerSemicircleWanted.Analysis.WignerSemicircleProblem
  (wignerMatrix wignerMatrix_isHermitian empiricalSpectralMeasureHerm semicircleLaw
    semicircleLaw_eq_semicircleReal wigner_semicircle)

section Helpers

private noncomputable def edgeTest (a x : ℝ) : ℝ := min 1 (max 0 (x - a))

private lemma continuous_edgeTest (a : ℝ) : Continuous (edgeTest a) := by
  unfold edgeTest
  fun_prop

private lemma edgeTest_nonneg (a x : ℝ) : 0 ≤ edgeTest a x := by
  exact le_min zero_le_one (le_max_left _ _)

private lemma edgeTest_bounded (a : ℝ) : ∃ M, ∀ x, ‖edgeTest a x‖ ≤ M := by
  refine ⟨1, fun x => ?_⟩
  rw [Real.norm_of_nonneg (edgeTest_nonneg a x)]
  exact min_le_left _ _

private lemma edgeTest_eq_zero {a x : ℝ} (h : x ≤ a) : edgeTest a x = 0 := by
  simp [edgeTest, max_eq_left (sub_nonpos.mpr h)]

private lemma integral_edgeTest_pos {a : ℝ} (ha : 0 ≤ a) (ha2 : a < 2) :
    0 < ∫ x, edgeTest a x ∂semicircleLaw := by
  rw [semicircleLaw_eq_semicircleReal, integral_semicircleReal]
  apply intervalIntegral.integral_pos (by norm_num)
    ((continuous_semicirclePDFReal.mul (continuous_edgeTest a)).continuousOn)
  · intro x _
    exact mul_nonneg (semicirclePDFReal_nonneg x) (edgeTest_nonneg a x)
  · refine ⟨(a + 2) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    apply mul_pos
    · unfold semicirclePDFReal
      apply div_pos
      · apply Real.sqrt_pos.mpr
        nlinarith
      · positivity
    · unfold edgeTest
      apply lt_min zero_lt_one
      exact lt_max_of_lt_right (by linarith)

open scoped Matrix.Norms.L2Operator in
private lemma eigenvalue_le_opNorm {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (j : Fin n) :
    hA.eigenvalues j ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  calc
    _ ≤ ‖hA.eigenvalues j‖ := le_abs_self _
    _ ≤ ‖A‖ := spectrum.norm_le_norm_of_mem (hA.eigenvalues_mem_spectrum_real j)
    _ = _ := (Matrix.l2_opNorm_toEuclideanCLM A).symm

private lemma integral_edgeTest_eq_zero {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) {c a : ℝ}
    (hc : 0 < c) (hA_bound : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ / c ≤ a) :
    ∫ x, edgeTest a x ∂(empiricalSpectralMeasureHerm hA).map (fun x : ℝ => x / c) = 0 := by
  have hφ : Measurable fun x : ℝ => x / c := by fun_prop
  have hf := (continuous_edgeTest a).measurable
  have hint : ∀ j : Fin n, Integrable (fun x => edgeTest a (x / c))
      (Measure.dirac (hA.eigenvalues j)) := fun j => integrable_dirac eNorm_lt_top
  rw [integral_map hφ.aemeasurable hf.aestronglyMeasurable, empiricalSpectralMeasureHerm,
    integral_smul_measure, integral_finsetSum_measure fun j _ => hint j]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  have he (j : Fin n) : edgeTest a (hA.eigenvalues j / c) = 0 := by
    apply edgeTest_eq_zero
    exact (div_le_div_of_nonneg_right (eigenvalue_le_opNorm (NeZero.pos n) hA j) hc.le).trans
      hA_bound
  simp only [he, Finset.sum_const_zero, mul_zero]

private lemma lower_bound_of_semicircle {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (ω : Ω)
    (hsc : ∀ (f : ℝ → ℝ), Continuous f → (∃ M, ∀ x, ‖f x‖ ≤ M) →
      Tendsto (fun n : ℕ => ∫ x, f x ∂(empiricalSpectralMeasureHerm
        (wignerMatrix_isHermitian X (n + 1) ω)).map
          (fun x : ℝ => x / Real.sqrt (n + 1 : ℕ))) atTop
        (𝓝 (∫ x, f x ∂semicircleLaw))) {a : ℝ} (ha : a < 2) :
    ∀ᶠ n : ℕ in atTop,
      a < ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (wignerMatrix X n ω)‖ / √n := by
  by_cases ha0 : a < 0
  · exact Eventually.of_forall fun n => lt_of_lt_of_le ha0 (by positivity)
  have hpos := integral_edgeTest_pos (le_of_not_gt ha0) ha
  have ht := hsc (edgeTest a) (continuous_edgeTest a) (edgeTest_bounded a)
  have h := (tendsto_order.mp ht).1 0 hpos
  apply (Filter.eventually_atTop.2 ?_)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨N + 1, fun m hm => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hn := hN n (by omega)
  by_contra! hbound
  have hz := integral_edgeTest_eq_zero (wignerMatrix_isHermitian X (n + 1) ω)
    (Real.sqrt_pos.mpr (by positivity)) hbound
  linarith

end Helpers

/-- **Bai–Yin theorem** (Bai and Yin 1988; Tao, *Topics in Random Matrix Theory*,
Theorem 2.3.24 with the lower bound from the semicircular law, Theorem 2.4.2
(not read; unverified)). Under the
hypotheses of `wigner_opNorm_le_two_add`, almost surely `‖M_n‖ / √n → 2`. -/
public theorem tendsto_wigner_opNorm_div_sqrt
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → ℕ → Ω → ℝ)
    (_hX_meas : ∀ i j, Measurable (X i j))
    (_hX_indep : iIndepFun
      (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (_hX_iid : ∀ i j i' j', i ≤ j → i' ≤ j' →
      ProbabilityTheory.IdentDistrib (X i j) (X i' j') μ μ)
    (_hX_int : ∀ i j, i ≤ j → Integrable (X i j) μ)
    (_hX_sq_int : ∀ i j, i ≤ j → Integrable (fun ω => (X i j ω) ^ 2) μ)
    (_hX_four_int : ∀ i j, i ≤ j → Integrable (fun ω => (X i j ω) ^ 4) μ)
    (_hX_mean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂μ = 0)
    (_hX_var : ∀ i j, i ≤ j → ∫ ω, (X i j ω) ^ 2 ∂μ = 1) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (wignerMatrix X n ω)‖ / √n)
      atTop (𝓝 2)
    := by
  filter_upwards [wigner_opNorm_le_two_add μ X _hX_meas _hX_indep _hX_iid _hX_int
    _hX_sq_int _hX_four_int _hX_mean _hX_var,
    wigner_semicircle μ X _hX_meas _hX_indep _hX_iid _hX_int _hX_sq_int _hX_mean _hX_var]
    with ω hu hl
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact lower_bound_of_semicircle X ω hl ha
  · intro b hb
    have hε : 0 < (b - 2) / 2 := by linarith
    filter_upwards [hu ((b - 2) / 2) hε, eventually_ge_atTop 1] with n hn hn1
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
    have hdiv := (div_le_iff₀ hs).mpr hn
    linarith

end MathlibExt.Probability.WignerOperatorNormWanted
