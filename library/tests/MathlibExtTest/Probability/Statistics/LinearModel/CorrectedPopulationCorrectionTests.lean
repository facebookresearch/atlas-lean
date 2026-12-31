/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.LinearModel.CorrectedPopulationCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for bias and variance of corrected population correction

Using a concrete `4 × 3` centered, unit-column-norm design matrix built from three orthogonal
Hadamard vectors in `ℝ⁴`, with singular values `s = (7/5, 1/5)` on `X_{(-1)}`:

1. `k = 1`, `σ = 2`: `D = 481/625`, nonzero bias, and variance `2500/481`.
2. `k = 2 = r`, `σ = 2`: `D = 9/25`, zero bias, and variance `100/9`.
3. `k = 0`, `σ = 2`: `D = 1`, variance `4`, and bias summing both components `j = 0, 1`.
4. `σ = 0`: degenerate noise gives variance `0` while keeping the same bias formula.
5. Hypothesis sharpness (`D = 0`): when `x = U.col 0` and `k = 1`, the design `[x, A]` is
   singular, `olsEstimator` returns `0`, and `bias = -β₀ = -5 ≠ 0` while the formula
   yields `0`.
-/

namespace MathlibExtTest.Probability.Statistics.LinearModel.CorrectedPopulationCorrection

open Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics
open MathlibExt.Probability.Statistics.LinearModel
open WantedExt.Biology.StatisticalGenetics

private noncomputable def e0 : Fin 4 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 2
  | 2 => -(1 / 2)
  | 3 => -(1 / 2)

private noncomputable def e1 : Fin 4 → ℝ
  | 0 => 1 / 2
  | 1 => -(1 / 2)
  | 2 => 1 / 2
  | 3 => -(1 / 2)

private noncomputable def e2 : Fin 4 → ℝ
  | 0 => 1 / 2
  | 1 => -(1 / 2)
  | 2 => -(1 / 2)
  | 3 => 1 / 2

private noncomputable def xVec : Fin 4 → ℝ :=
  fun i => (3 / 5) * e0 i + (12 / 25) * e1 i + (16 / 25) * e2 i

private noncomputable def UMat : Matrix (Fin 4) (Fin 2) ℝ :=
  fun i j => if j = 0 then e1 i else e2 i

private noncomputable def VMat : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j =>
    let c := (Real.sqrt 2)⁻¹
    if i = 1 ∧ j = 1 then -c else c

private noncomputable def sVec : Fin 2 → ℝ :=
  fun j => if j = 0 then 7 / 5 else 1 / 5

private noncomputable def XMat : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i => Fin.cons (xVec i) ((UMat * diagonal sVec * VMatᵀ) i)

private lemma hU_orth : UMatᵀ * UMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, UMat, e1, e2] <;> norm_num

private lemma hV_orth : VMatᵀ * VMat = 1 := by
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, VMat] <;> linarith

private lemma hs_anti : StrictAnti sVec := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [sVec]; norm_num

private lemma hs_pos : ∀ j : Fin 2, 0 < sVec j := by
  intro j
  fin_cases j <;> simp [sVec]

private lemma hX_sub : XMat.submatrix id Fin.succ = UMat * diagonal sVec * VMatᵀ := by
  ext i j
  simp [XMat]

private lemma hX_sum : ∀ j : Fin 3, ∑ i : Fin 4, XMat i j = 0 := by
  intro j
  refine Fin.cases ?_ (fun t => ?_) j
  · simp [XMat, xVec, e0, e1, e2, Fin.sum_univ_four]; norm_num
  · have hrow : ∀ i : Fin 4,
        XMat i t.succ = (UMat * diagonal sVec * VMatᵀ) i t := fun i => by
      simp [XMat]
    simp_rw [hrow]
    fin_cases t <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, UMat, diagonal,
        VMat, sVec, e1, e2] <;> ring

private lemma hX_norm : ∀ j : Fin 3, XMat.col j ⬝ᵥ XMat.col j = 1 := by
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  intro j
  refine Fin.cases ?_ (fun t => ?_) j
  · simp [XMat, dotProduct, Fin.sum_univ_four, xVec, e0, e1, e2]; norm_num
  · have hcol : XMat.col t.succ = (UMat * diagonal sVec * VMatᵀ).col t := by
      ext i; simp [XMat]
    rw [hcol]
    fin_cases t <;>
      simp [dotProduct, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, UMat, diagonal,
        VMat, sVec, e1, e2] <;>
      nlinarith [hsq]

private lemma xVec_dot_U0 : xVec ⬝ᵥ UMat.col 0 = 12 / 25 := by
  simp [dotProduct, Fin.sum_univ_four, xVec, UMat, e0, e1, e2]; norm_num

private lemma xVec_dot_U1 : xVec ⬝ᵥ UMat.col 1 = 16 / 25 := by
  simp [dotProduct, Fin.sum_univ_four, xVec, UMat, e0, e1, e2]; norm_num

private lemma xVec_dot_self : xVec ⬝ᵥ xVec = 1 := by
  simp [dotProduct, Fin.sum_univ_four, xVec, e0, e1, e2]; norm_num

private noncomputable def stdNoise (σ : ℝ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 4)) :=
  ⟨multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ)), inferInstance⟩

private lemma stdNoise_hasLaw (σ : ℝ) :
    HasLaw (fun ω : EuclideanSpace ℝ (Fin 4) => ω)
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ))) (stdNoise σ) := by
  refine ⟨aemeasurable_id, ?_⟩
  change Measure.map id (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ))) = _
  simp

private lemma stdNoise_integrable (σ : ℝ) :
    Integrable (fun ω : EuclideanSpace ℝ (Fin 4) => ω) (stdNoise σ : Measure _) :=
  (stdNoise_hasLaw σ).hasGaussianLaw.integrable

-- Concrete test at `k = 1`, `σ = 2`, `β = (5, 1, 0)`: `D = 481/625`, explicit nonzero bias,
-- and variance `2500/481`.
example :
    let β : Fin 3 → ℝ := fun i => if i = 0 then 5 else if i = 1 then 1 else 0
    let μ := stdNoise 2
    let x := XMat.col 0
    let A := UMat.submatrix id (Fin.castLE (by decide : 1 ≤ 2))
    let D := x ⬝ᵥ x - (x ᵥ* A) ⬝ᵥ (x ᵥ* A)
    let γ := (diagonal sVec * VMatᵀ) *ᵥ (β ∘ Fin.succ)
    let Z : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i => Fin.cons (x i) (A i)
    let Y := fun ω => WithLp.toLp 2 (XMat *ᵥ β) + ω
    let αhat := fun ω => olsEstimator Z (Y ω).ofLp 0
    have hα : Integrable αhat (μ : Measure (EuclideanSpace ℝ (Fin 4))) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integrable_comp <|
        (olsMatrix Z).toEuclideanLin.toContinuousLinearMap.integrable_comp <|
          (integrable_const (WithLp.toLp 2 (XMat *ᵥ β))).add (stdNoise_integrable 2)
    D = 481 / 625 ∧
    EstimationRisk.bias αhat μ (β 0) hα = ((16 / 25) * γ 1) / (481 / 625) ∧
    EstimationRisk.bias αhat μ (β 0) hα ≠ 0 ∧
    variance αhat μ = 2500 / 481 := by
  intro β μ x A D γ Z Y αhat hα
  have hx0 : x = xVec := by ext i; simp [x, XMat, Function.swap]
  have hD_val : D = 481 / 625 := by
    have ha0 : (x ᵥ* A) 0 = 12 / 25 := by
      have : (x ᵥ* A) 0 = xVec ⬝ᵥ UMat.col 0 := by
        simp [hx0, A, Matrix.vecMul, dotProduct]
      rw [this, xVec_dot_U0]
    have hxself : x ⬝ᵥ x = 1 := by rw [hx0, xVec_dot_self]
    change x ⬝ᵥ x - (x ᵥ* A) ⬝ᵥ (x ᵥ* A) = 481 / 625
    rw [hxself, dotProduct, Fin.sum_univ_one, ha0]
    norm_num
  have hD_pos : 0 < D := by rw [hD_val]; norm_num
  have hres := cpc_bias_variance μ XMat β 2 (fun ω => ω) (stdNoise_hasLaw 2) UMat VMat sVec
    (by decide : 1 ≤ 2) hX_sum hX_norm hU_orth hV_orth hs_anti hs_pos hX_sub hD_pos
  have hbias_eq : EstimationRisk.bias αhat μ (β 0) hα = ((16 / 25) * γ 1) / (481 / 625) := by
    have hb : EstimationRisk.bias αhat μ (β 0) hα =
        (∑ j : Fin 2 with 1 ≤ j.val, (x ⬝ᵥ UMat.col j) * γ j) / D := hres.1
    rw [hb, hD_val]
    have hfilt : (Finset.univ.filter fun j : Fin 2 => 1 ≤ j.val) = {1} := by decide
    rw [hfilt, Finset.sum_singleton, hx0, xVec_dot_U1]
  have hγ1 : γ 1 = (1 / 5) * (Real.sqrt 2)⁻¹ := by
    simp [γ, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
      diagonal, sVec, VMat, β]
  refine ⟨hD_val, hbias_eq, ?_, ?_⟩
  · rw [hbias_eq, hγ1]
    positivity
  · have hv : variance αhat μ = (2 : ℝ) ^ 2 / D := hres.2
    rw [hv, hD_val]
    norm_num

-- Boundary case `k = r = 2`: the bias vanishes and variance is `4 / (9/25) = 100/9`.
example (β : Fin 3 → ℝ) :
    let μ := stdNoise 2
    let x := XMat.col 0
    let A := UMat.submatrix id (Fin.castLE (le_refl 2))
    let D := x ⬝ᵥ x - (x ᵥ* A) ⬝ᵥ (x ᵥ* A)
    let Z : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i => Fin.cons (x i) (A i)
    let Y := fun ω => WithLp.toLp 2 (XMat *ᵥ β) + ω
    let αhat := fun ω => olsEstimator Z (Y ω).ofLp 0
    have hα : Integrable αhat (μ : Measure (EuclideanSpace ℝ (Fin 4))) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).integrable_comp <|
        (olsMatrix Z).toEuclideanLin.toContinuousLinearMap.integrable_comp <|
          (integrable_const (WithLp.toLp 2 (XMat *ᵥ β))).add (stdNoise_integrable 2)
    D = 9 / 25 ∧ EstimationRisk.bias αhat μ (β 0) hα = 0 ∧ variance αhat μ = 100 / 9 := by
  intro μ x A D Z Y αhat hα
  have hx0 : x = xVec := by ext i; simp [x, XMat, Function.swap]
  have hD_val : D = 9 / 25 := by
    have ha0 : (x ᵥ* A) 0 = 12 / 25 := by
      have : (x ᵥ* A) 0 = xVec ⬝ᵥ UMat.col 0 := by simp [hx0, A, Matrix.vecMul, dotProduct]
      rw [this, xVec_dot_U0]
    have ha1 : (x ᵥ* A) 1 = 16 / 25 := by
      have : (x ᵥ* A) 1 = xVec ⬝ᵥ UMat.col 1 := by simp [hx0, A, Matrix.vecMul, dotProduct]
      rw [this, xVec_dot_U1]
    have hxself : x ⬝ᵥ x = 1 := by rw [hx0, xVec_dot_self]
    change x ⬝ᵥ x - (x ᵥ* A) ⬝ᵥ (x ᵥ* A) = 9 / 25
    rw [hxself, dotProduct, Fin.sum_univ_two, ha0, ha1]
    norm_num
  have hD_pos : 0 < D := by rw [hD_val]; norm_num
  have hres := cpc_bias_variance μ XMat β 2 (fun ω => ω) (stdNoise_hasLaw 2) UMat VMat sVec
    (le_refl 2) hX_sum hX_norm hU_orth hV_orth hs_anti hs_pos hX_sub hD_pos
  refine ⟨hD_val, ?_, ?_⟩
  · have hb : EstimationRisk.bias αhat μ (β 0) hα =
        (∑ j : Fin 2 with 2 ≤ j.val,
          (x ⬝ᵥ UMat.col j) *
            ((diagonal sVec * VMatᵀ) *ᵥ (β ∘ Fin.succ)) j) / D := hres.1
    rw [hb]
    have hfilt : (Finset.univ.filter fun j : Fin 2 => 2 ≤ j.val) = ∅ := by decide
    rw [hfilt, Finset.sum_empty, zero_div]
  · have hv : variance αhat μ = (2 : ℝ) ^ 2 / D := hres.2
    rw [hv, hD_val]
    norm_num

-- Boundary case `k = 0`, `σ = 2`: `D = 1`, variance is `4`, and bias sums `j = 0, 1`.
example (β : Fin 3 → ℝ) :
    let μ := stdNoise 2
    let x := XMat.col 0
    let A := UMat.submatrix id (Fin.castLE (Nat.zero_le 2))
    let D := x ⬝ᵥ x - (x ᵥ* A) ⬝ᵥ (x ᵥ* A)
    let γ := (diagonal sVec * VMatᵀ) *ᵥ (β ∘ Fin.succ)
    let Z : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i => Fin.cons (x i) (A i)
    let Y := fun ω => WithLp.toLp 2 (XMat *ᵥ β) + ω
    let αhat := fun ω => olsEstimator Z (Y ω).ofLp 0
    have hα : Integrable αhat (μ : Measure (EuclideanSpace ℝ (Fin 4))) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp <|
        (olsMatrix Z).toEuclideanLin.toContinuousLinearMap.integrable_comp <|
          (integrable_const (WithLp.toLp 2 (XMat *ᵥ β))).add (stdNoise_integrable 2)
    D = 1 ∧
    EstimationRisk.bias αhat μ (β 0) hα = (12 / 25) * γ 0 + (16 / 25) * γ 1 ∧
    variance αhat μ = 4 := by
  intro μ x A D γ Z Y αhat hα
  have hx0 : x = xVec := by ext i; simp [x, XMat, Function.swap]
  have hD_val : D = 1 := by
    have hxself : x ⬝ᵥ x = 1 := by rw [hx0, xVec_dot_self]
    change x ⬝ᵥ x - (x ᵥ* A) ⬝ᵥ (x ᵥ* A) = 1
    rw [hxself]; simp [dotProduct]
  have hD_pos : 0 < D := by rw [hD_val]; norm_num
  have hres := cpc_bias_variance μ XMat β 2 (fun ω => ω) (stdNoise_hasLaw 2) UMat VMat sVec
    (Nat.zero_le 2) hX_sum hX_norm hU_orth hV_orth hs_anti hs_pos hX_sub hD_pos
  refine ⟨hD_val, ?_, ?_⟩
  · have hb : EstimationRisk.bias αhat μ (β 0) hα =
        (∑ j : Fin 2 with 0 ≤ j.val, (x ⬝ᵥ UMat.col j) * γ j) / D := hres.1
    rw [hb, hD_val, div_one]
    have hfilt : (Finset.univ.filter fun j : Fin 2 => 0 ≤ j.val) = Finset.univ := by decide
    rw [hfilt, Fin.sum_univ_two, hx0, xVec_dot_U0, xVec_dot_U1]
  · have hv : variance αhat μ = (2 : ℝ) ^ 2 / D := hres.2
    rw [hv, hD_val]; norm_num

-- Boundary case `k = 0` with degenerate noise `σ = 0`: `D = 1` and variance is `0`.
example (β : Fin 3 → ℝ) :
    let μ := stdNoise 0
    let x := XMat.col 0
    let A := UMat.submatrix id (Fin.castLE (Nat.zero_le 2))
    let D := x ⬝ᵥ x - (x ᵥ* A) ⬝ᵥ (x ᵥ* A)
    let γ := (diagonal sVec * VMatᵀ) *ᵥ (β ∘ Fin.succ)
    let Z : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i => Fin.cons (x i) (A i)
    let Y := fun ω => WithLp.toLp 2 (XMat *ᵥ β) + ω
    let αhat := fun ω => olsEstimator Z (Y ω).ofLp 0
    have hα : Integrable αhat (μ : Measure (EuclideanSpace ℝ (Fin 4))) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp <|
        (olsMatrix Z).toEuclideanLin.toContinuousLinearMap.integrable_comp <|
          (integrable_const (WithLp.toLp 2 (XMat *ᵥ β))).add (stdNoise_integrable 0)
    D = 1 ∧
    EstimationRisk.bias αhat μ (β 0) hα = (12 / 25) * γ 0 + (16 / 25) * γ 1 ∧
    variance αhat μ = 0 := by
  intro μ x A D γ Z Y αhat hα
  have hx0 : x = xVec := by ext i; simp [x, XMat, Function.swap]
  have hD_val : D = 1 := by
    have hxself : x ⬝ᵥ x = 1 := by rw [hx0, xVec_dot_self]
    change x ⬝ᵥ x - (x ᵥ* A) ⬝ᵥ (x ᵥ* A) = 1
    rw [hxself]; simp [dotProduct]
  have hD_pos : 0 < D := by rw [hD_val]; norm_num
  have hres := cpc_bias_variance μ XMat β 0 (fun ω => ω) (stdNoise_hasLaw 0) UMat VMat sVec
    (Nat.zero_le 2) hX_sum hX_norm hU_orth hV_orth hs_anti hs_pos hX_sub hD_pos
  refine ⟨hD_val, ?_, ?_⟩
  · have hb : EstimationRisk.bias αhat μ (β 0) hα =
        (∑ j : Fin 2 with 0 ≤ j.val, (x ⬝ᵥ UMat.col j) * γ j) / D := hres.1
    rw [hb, hD_val, div_one]
    have hfilt : (Finset.univ.filter fun j : Fin 2 => 0 ≤ j.val) = Finset.univ := by decide
    rw [hfilt, Fin.sum_univ_two, hx0, xVec_dot_U0, xVec_dot_U1]
  · have hv : variance αhat μ = (0 : ℝ) ^ 2 / D := hres.2
    rw [hv, hD_val]; norm_num

-- Hypothesis sharpness: when `x = U.col 0` and `k = 1`, `D = 0`, `olsMatrix [x, x] = 0`,
-- so `bias αhat μ (β 0) = -5 ≠ 0` while the bias formula evaluates to `0` (division by zero).
example :
    let Xdup : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of fun i => Fin.cons (e1 i) ((UMat * diagonal sVec * VMatᵀ) i)
    let β : Fin 3 → ℝ := fun i => if i = 0 then 5 else 0
    let μ := stdNoise 1
    let x := Xdup.col 0
    let A := UMat.submatrix id (Fin.castLE (by decide : 1 ≤ 2))
    let D := x ⬝ᵥ x - (x ᵥ* A) ⬝ᵥ (x ᵥ* A)
    let γ := (diagonal sVec * VMatᵀ) *ᵥ (β ∘ Fin.succ)
    let Z : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i => Fin.cons (x i) (A i)
    let Y := fun ω => WithLp.toLp 2 (Xdup *ᵥ β) + ω
    let αhat := fun ω => olsEstimator Z (Y ω).ofLp 0
    have hα : Integrable αhat (μ : Measure (EuclideanSpace ℝ (Fin 4))) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integrable_comp <|
        (olsMatrix Z).toEuclideanLin.toContinuousLinearMap.integrable_comp <|
          (integrable_const (WithLp.toLp 2 (Xdup *ᵥ β))).add (stdNoise_integrable 1)
    D = 0 ∧
    EstimationRisk.bias αhat μ (β 0) hα ≠
      (∑ j : Fin 2 with 1 ≤ j.val, (x ⬝ᵥ UMat.col j) * γ j) / D := by
  intro Xdup β μ x A D γ Z Y αhat hα
  have hx : x = e1 := by ext i; simp [x, Xdup, Function.swap]
  have hD0 : D = 0 := by
    have he1 : e1 ⬝ᵥ e1 = 1 := by simp [dotProduct, Fin.sum_univ_four, e1]; norm_num
    have ha0 : (x ᵥ* A) 0 = 1 := by
      simp [hx, A, UMat, Matrix.vecMul, dotProduct, Fin.sum_univ_four, e1]; norm_num
    have hxself : x ⬝ᵥ x = 1 := by rw [hx, he1]
    change x ⬝ᵥ x - (x ᵥ* A) ⬝ᵥ (x ᵥ* A) = 0
    rw [hxself, dotProduct, Fin.sum_univ_one, ha0]
    norm_num
  have hdet0 : (Zᵀ * Z).det = 0 := by
    rw [Matrix.det_fin_two]
    have hcol : ∀ i : Fin 4, Z i 0 = e1 i ∧ Z i 1 = e1 i := fun i => by
      simp [Z, hx, A, UMat]
    simp [Matrix.mul_apply, Fin.sum_univ_four, (hcol _).1, (hcol _).2, e1]
  have hinv0 : (Zᵀ * Z)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ (by
    rw [hdet0]; exact not_isUnit_zero)
  have hα0 : αhat = fun _ => 0 := by
    funext ω
    simp [αhat, olsEstimator, olsMatrix_eq, hinv0]
  refine ⟨hD0, ?_⟩
  rw [hD0, div_zero, EstimationRisk.bias_eq_integral, hα0]
  simp [β]

end MathlibExtTest.Probability.Statistics.LinearModel.CorrectedPopulationCorrection
