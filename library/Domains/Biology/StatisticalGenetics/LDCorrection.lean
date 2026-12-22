/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# LD correction of cross-population genetic correlation

Under the hypotheses of `ld_corrected_cross_population_correlation` (in particular positive
scales `σ₁, σ₂ > 0`, invertible genotyped blocks, and nonzero population regression maps), for
Gaussian causal effects with raw second moment `σₖ² I` and cross-population raw second moment
`ρ_b σ₁ σ₂ I`, the large-sample joint-fit effects
`gₖ = S_GG,k⁻¹ S_GA,k bₖ` satisfy `ρ_g = ρ_b * tau M₁ M₂`, where `ρ_g` is the
normalized uncentered expected dot product and `tau` is the
normalized Frobenius product of the regression maps. The proof computes the
expected dot products of the transformed effects by expanding them into triple
sums and collapsing the diagonal second moments, shows the factor `tau` has
absolute value at most one by Cauchy–Schwarz, and derives the division recovery
and the reference-panel correction estimate.

## Main results

* `regressionMap`: the joint-regression map `S_GG⁻¹ S_GA`.
* `tau`: the normalized Frobenius product of equally shaped real matrices.
* `geneticCorrelation`: correlation of random effect vectors by expected dot products.
* `ld_corrected_cross_population_correlation`: the LD correction identity, division
  recovery, the `|tau| ≤ 1` bound, the identity correction for equal maps, and the
  reference-panel correction estimate.

## References

* K. J. Galinsky, Y. A. Reshef, H. K. Finucane et al., "Estimating cross-population genetic
  correlations of causal effect sizes", Genetic Epidemiology 43 (2019), 180–188,
  https://doi.org/10.1002/gepi.22173, PMCID PMC6375794, Materials and Methods,
  "Genotype-phenotype model" and "Estimating ρ_g/ρ_b".
-/

@[expose] public section

namespace WantedExt.Biology.LDCorrectionWanted

open MeasureTheory ProbabilityTheory

/-- The joint-regression map `S_GG⁻¹ S_GA` for the fixed genotyped SNP subset `G`.
The inverse is totalized; invertibility is required in the wanted statement. -/
noncomputable def regressionMap {M M_G : ℕ} (G : Fin M_G ↪ Fin M)
    (S : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin M_G) (Fin M) ℝ :=
  (S.submatrix G G)⁻¹ * S.submatrix G id

/-- The normalized Frobenius product of equally shaped real matrices.
Real division and square root retain their totalized values at degenerate inputs. -/
noncomputable def tau {M M_G : ℕ} (A B : Matrix (Fin M_G) (Fin M) ℝ) : ℝ :=
  Matrix.trace (A * B.transpose) /
    Real.sqrt (Matrix.trace (A * A.transpose) * Matrix.trace (B * B.transpose))

/-- Correlation of random effect vectors, defined by their expected dot products. -/
noncomputable def geneticCorrelation {Ω : Type*} [MeasurableSpace Ω] {M_G : ℕ}
    (μ : Measure Ω) (g₁ g₂ : Ω → Fin M_G → ℝ) : ℝ :=
  (∫ ω, dotProduct (g₁ ω) (g₂ ω) ∂μ) /
    Real.sqrt ((∫ ω, dotProduct (g₁ ω) (g₁ ω) ∂μ) *
      (∫ ω, dotProduct (g₂ ω) (g₂ ω) ∂μ))

/-- The trace of `A * Bᵀ` is the sum of entrywise products. -/
private lemma trace_mul_transpose_eq_sum {M M_G : ℕ}
    (A B : Matrix (Fin M_G) (Fin M) ℝ) :
    Matrix.trace (A * B.transpose) = ∑ a, ∑ i, A a i * B a i := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- The self-product trace is a sum of squares, hence nonnegative. -/
private lemma trace_self_nonneg {M M_G : ℕ} (A : Matrix (Fin M_G) (Fin M) ℝ) :
    0 ≤ Matrix.trace (A * A.transpose) := by
  rw [trace_mul_transpose_eq_sum]
  exact Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- A nonzero matrix has positive self-product trace. -/
private lemma trace_self_pos {M M_G : ℕ} {A : Matrix (Fin M_G) (Fin M) ℝ}
    (hA : A ≠ 0) : 0 < Matrix.trace (A * A.transpose) := by
  rw [trace_mul_transpose_eq_sum]
  obtain ⟨a, i, hai⟩ : ∃ a i, A a i ≠ 0 := by
    by_contra hcon
    simp only [not_exists] at hcon
    exact hA (Matrix.ext fun a i => by simpa using hcon a i)
  exact Finset.sum_pos' (fun a _ =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg _) ⟨a, Finset.mem_univ a,
    Finset.sum_pos' (fun i _ => mul_self_nonneg _)
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hai⟩⟩

/-- Cauchy–Schwarz for the Frobenius product over a product index set. -/
private lemma frob_cs {M M_G : ℕ} (A B : Matrix (Fin M_G) (Fin M) ℝ) :
    (∑ a, ∑ i, A a i * B a i) ^ 2
      ≤ (∑ a, ∑ i, A a i * A a i) * (∑ a, ∑ i, B a i * B a i) := by
  have hprod : ∀ F : (Fin M_G × Fin M) → ℝ,
      (∑ x, F x) = ∑ a, ∑ i, F (a, i) := by
    intro F
    rw [← Finset.univ_product_univ, Finset.sum_product]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x : Fin M_G × Fin M => A x.1 x.2) (fun x => B x.1 x.2)
  rw [hprod, hprod, hprod] at hcs
  simpa [pow_two] using hcs

/-- The normalized Frobenius product has absolute value at most one. -/
private lemma tau_abs_le_one {M M_G : ℕ} (A B : Matrix (Fin M_G) (Fin M) ℝ) :
    |tau A B| ≤ 1 := by
  have hcs : (Matrix.trace (A * B.transpose)) ^ 2
      ≤ Matrix.trace (A * A.transpose) * Matrix.trace (B * B.transpose) := by
    rw [trace_mul_transpose_eq_sum, trace_mul_transpose_eq_sum,
      trace_mul_transpose_eq_sum]
    exact frob_cs A B
  have hnn : 0 ≤ Matrix.trace (A * A.transpose) * Matrix.trace (B * B.transpose) :=
    mul_nonneg (trace_self_nonneg A) (trace_self_nonneg B)
  by_cases hP : Matrix.trace (A * A.transpose) * Matrix.trace (B * B.transpose) = 0
  · have hT : Matrix.trace (A * B.transpose) = 0 := by
      rw [hP] at hcs
      have h0 : (Matrix.trace (A * B.transpose)) ^ 2 = 0 :=
        le_antisymm hcs (sq_nonneg _)
      exact sq_eq_zero_iff.mp h0
    unfold tau
    rw [hT]
    simp
  · have hpos : 0 < Matrix.trace (A * A.transpose) * Matrix.trace (B * B.transpose) :=
      lt_of_le_of_ne hnn (Ne.symm hP)
    have hsqrt : 0 < Real.sqrt (Matrix.trace (A * A.transpose) * Matrix.trace (B * B.transpose)) :=
      Real.sqrt_pos.mpr hpos
    have habs : |Matrix.trace (A * B.transpose)|
        ≤ Real.sqrt (Matrix.trace (A * A.transpose) * Matrix.trace (B * B.transpose)) := by
      conv_lhs => rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs
    unfold tau
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_one hsqrt).mpr habs

/-- Equal nonzero maps give the identity correction. -/
private lemma tau_self {M M_G : ℕ} {A : Matrix (Fin M_G) (Fin M) ℝ}
    (hA : A ≠ 0) : tau A A = 1 := by
  have hT : 0 < Matrix.trace (A * A.transpose) := trace_self_pos hA
  unfold tau
  rw [Real.sqrt_mul_self (le_of_lt hT), div_self (ne_of_gt hT)]

/-- A zero left map gives a zero factor. -/
private lemma tau_eq_zero_of_left_eq_zero {M M_G : ℕ}
    {A : Matrix (Fin M_G) (Fin M) ℝ} (B : Matrix (Fin M_G) (Fin M) ℝ)
    (hA : A = 0) : tau A B = 0 := by
  unfold tau
  simp only [hA, Matrix.zero_mul, Matrix.trace_zero, zero_div]

/-- Square integrability of each coordinate of a Gaussian vector. -/
private lemma memLp_coord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℕ} {b : Ω → Fin M → ℝ} (hb : HasGaussianLaw b μ) (i : Fin M) :
    MemLp (fun ω => b ω i) 2 μ := by
  have h := hb.memLp (p := 2) (by simp)
  have h2 := h.continuousLinearMap_comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) i)
  simpa using h2

/-- Expectation of a bilinear form of transformed effects as a triple sum. -/
private lemma integral_dot_mulVec
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {M M_G : ℕ} (M₁ M₂ : Matrix (Fin M_G) (Fin M) ℝ)
    (b₁ b₂ : Ω → Fin M → ℝ)
    (hmem₁ : ∀ i, MemLp (fun ω => b₁ ω i) 2 μ)
    (hmem₂ : ∀ j, MemLp (fun ω => b₂ ω j) 2 μ)
    (c : Fin M → Fin M → ℝ)
    (hmom : ∀ i j, ∫ ω, b₁ ω i * b₂ ω j ∂μ = c i j) :
    ∫ ω, dotProduct (M₁.mulVec (b₁ ω)) (M₂.mulVec (b₂ ω)) ∂μ
      = ∑ a, ∑ i, ∑ j, M₁ a i * M₂ a j * c i j := by
  have hInt : ∀ a i j,
      Integrable (fun ω => M₁ a i * M₂ a j * (b₁ ω i * b₂ ω j)) μ := by
    intro a i j
    have hmul : MemLp ((fun ω => b₁ ω i) * (fun ω => b₂ ω j)) 1 μ :=
      (hmem₁ i).mul (hmem₂ j)
    have hint : Integrable ((fun ω => b₁ ω i) * (fun ω => b₂ ω j)) μ :=
      hmul.integrable (le_refl 1)
    simpa using hint.const_mul (M₁ a i * M₂ a j)
  have hIntJ : ∀ a i,
      Integrable (fun ω => ∑ j, M₁ a i * M₂ a j * (b₁ ω i * b₂ ω j)) μ :=
    fun a i => integrable_finsetSum _ (fun j _ => hInt a i j)
  have hIntI : ∀ a,
      Integrable (fun ω => ∑ i, ∑ j, M₁ a i * M₂ a j * (b₁ ω i * b₂ ω j)) μ :=
    fun a => integrable_finsetSum _ (fun i _ => hIntJ a i)
  have hfun : ∀ ω, dotProduct (M₁.mulVec (b₁ ω)) (M₂.mulVec (b₂ ω))
      = ∑ a, ∑ i, ∑ j, M₁ a i * M₂ a j * (b₁ ω i * b₂ ω j) := by
    intro ω
    change ∑ a, M₁.mulVec (b₁ ω) a * M₂.mulVec (b₂ ω) a
      = ∑ a, ∑ i, ∑ j, M₁ a i * M₂ a j * (b₁ ω i * b₂ ω j)
    simp_rw [Matrix.mulVec_apply_eq_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hEq : (fun ω => dotProduct (M₁.mulVec (b₁ ω)) (M₂.mulVec (b₂ ω)))
      = (fun ω => ∑ a, ∑ i, ∑ j, M₁ a i * M₂ a j * (b₁ ω i * b₂ ω j)) :=
    funext hfun
  rw [hEq, integral_finsetSum _ (fun a _ => hIntI a)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun i _ => hIntJ a i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hInt a i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, hmom]

/-- A diagonal second moment collapses against the regression maps. -/
private lemma diag_sum_eq {M M_G : ℕ} (A B : Matrix (Fin M_G) (Fin M) ℝ) (K : ℝ) :
    (∑ a, ∑ i, ∑ j, A a i * B a j * (if i = j then K else 0))
      = K * Matrix.trace (A * B.transpose) := by
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [trace_mul_transpose_eq_sum]
  simp only [← Finset.sum_mul]
  ring

/-- **LD correction of cross-population genetic correlation.** For Gaussian causal
effects with second moment `σₖ² I` and cross-population second moment `ρ_b σ₁ σ₂ I`, the
large-sample joint-fit effects `gₖ = S_GG,k⁻¹ S_GA,k bₖ` satisfy
`ρ_g = ρ_b * tau M₁ M₂`, where `geneticCorrelation` (`ρ_g`) is the normalized uncentered expected
dot product and `|tau M₁ M₂| ≤ 1`. When `tau M₁ M₂ ≠ 0`, division recovers `ρ_b = ρ_g / tau M₁ M₂`.
Reference-panel maps with invertible genotyped blocks and `tau MHat₁ MHat₂ ≠ 0` give the corrected
estimate `ρHat_g / tau MHat₁ MHat₂`; its absolute value does not decrease, and equal nonzero maps
give the identity correction.

The positive root-mean-square scales `σ₁, σ₂ > 0`, invertible genotyped LD blocks, and nonzero
population regression maps `M₁, M₂` ensure nondegeneracy of the uncentered correlation and `tau`.
`HasGaussianLaw` supplies almost-everywhere measurability and square integrability, including
for each coordinate. Centering is not assumed: only under the additional assumption of zero mean
do these raw second moments coincide with covariances and `σ₁, σ₂` with standard deviations. Both
populations and both reference panels use the same SNP embedding `G`. The correction of an estimate
requires `tau MHat₁ MHat₂ ≠ 0` for the estimated maps themselves.

This states the exact regression-map result, rather than the source's separate LD trace-ratio
approximation, which additionally treats genotyped effects as isotropic. It makes no convergence
claim for finite-sample regression, and no claim that the raw-correlation squared-LD bias
adjustment debiases the regression-map Frobenius products.

Source: K. J. Galinsky, Y. A. Reshef, H. K. Finucane et al., "Estimating cross-population genetic
correlations of causal effect sizes", Genetic Epidemiology 43 (2019), 180–188,
https://doi.org/10.1002/gepi.22173, PMCID PMC6375794, Materials and Methods,
"Genotype-phenotype model" and "Estimating ρ_g/ρ_b". -/
public theorem ld_corrected_cross_population_correlation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M M_G : ℕ) (G : Fin M_G ↪ Fin M)
    (S₁ S₂ : Matrix (Fin M) (Fin M) ℝ)
    (hInv₁ : IsUnit (S₁.submatrix G G).det)
    (hInv₂ : IsUnit (S₂.submatrix G G).det)
    (b₁ b₂ : Ω → Fin M → ℝ) (σ₁ σ₂ ρ_b : ℝ)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hGaussian₁ : HasGaussianLaw b₁ μ) (hGaussian₂ : HasGaussianLaw b₂ μ)
    (hMoment₁ : ∀ i j, ∫ ω, b₁ ω i * b₁ ω j ∂μ = if i = j then σ₁ ^ 2 else 0)
    (hMoment₂ : ∀ i j, ∫ ω, b₂ ω i * b₂ ω j ∂μ = if i = j then σ₂ ^ 2 else 0)
    (hCross : ∀ i j, ∫ ω, b₁ ω i * b₂ ω j ∂μ =
      if i = j then ρ_b * σ₁ * σ₂ else 0)
    (hMap₁ : regressionMap G S₁ ≠ 0) (hMap₂ : regressionMap G S₂ ≠ 0) :
    let M₁ := regressionMap G S₁
    let M₂ := regressionMap G S₂
    let g₁ := fun ω => M₁.mulVec (b₁ ω)
    let g₂ := fun ω => M₂.mulVec (b₂ ω)
    let ρ_g := geneticCorrelation μ g₁ g₂
    ρ_g = ρ_b * tau M₁ M₂ ∧
    (tau M₁ M₂ ≠ 0 → ρ_g / tau M₁ M₂ = ρ_b) ∧
    |tau M₁ M₂| ≤ 1 ∧
    (M₁ = M₂ → tau M₁ M₂ = 1 ∧ ρ_g = ρ_b ∧
      ∀ ρHat_g : ℝ, ρHat_g / tau M₁ M₂ = ρHat_g) ∧
    (∀ (SHat₁ SHat₂ : Matrix (Fin M) (Fin M) ℝ),
      IsUnit (SHat₁.submatrix G G).det → IsUnit (SHat₂.submatrix G G).det →
      let MHat₁ := regressionMap G SHat₁
      let MHat₂ := regressionMap G SHat₂
      tau MHat₁ MHat₂ ≠ 0 →
      |tau MHat₁ MHat₂| ≤ 1 ∧
      ∀ ρHat_g : ℝ,
        let ρHat_b := ρHat_g / tau MHat₁ MHat₂
        ρHat_b * tau MHat₁ MHat₂ = ρHat_g ∧
        |ρHat_g| ≤ |ρHat_b| ∧
        (MHat₁ = MHat₂ → ρHat_b = ρHat_g)) := by
  intro M₁ M₂ g₁ g₂ ρ_g
  have _ := hInv₁
  have _ := hInv₂
  have hM₁ : M₁ ≠ 0 := hMap₁
  have hM₂ : M₂ ≠ 0 := hMap₂
  have hmem₁ : ∀ i, MemLp (fun ω => b₁ ω i) 2 μ := fun i => memLp_coord hGaussian₁ i
  have hmem₂ : ∀ j, MemLp (fun ω => b₂ ω j) 2 μ := fun j => memLp_coord hGaussian₂ j
  have hT₁ : 0 < Matrix.trace (M₁ * M₁.transpose) := trace_self_pos hM₁
  have hT₂ : 0 < Matrix.trace (M₂ * M₂.transpose) := trace_self_pos hM₂
  have hI12 : ∫ ω, dotProduct (g₁ ω) (g₂ ω) ∂μ
      = ρ_b * σ₁ * σ₂ * Matrix.trace (M₁ * M₂.transpose) := by
    have h := integral_dot_mulVec μ M₁ M₂ b₁ b₂ hmem₁ hmem₂ _ hCross
    simp only [diag_sum_eq] at h
    exact h
  have hI11 : ∫ ω, dotProduct (g₁ ω) (g₁ ω) ∂μ
      = σ₁ ^ 2 * Matrix.trace (M₁ * M₁.transpose) := by
    have h := integral_dot_mulVec μ M₁ M₁ b₁ b₁ hmem₁ hmem₁ _ hMoment₁
    simp only [diag_sum_eq] at h
    exact h
  have hI22 : ∫ ω, dotProduct (g₂ ω) (g₂ ω) ∂μ
      = σ₂ ^ 2 * Matrix.trace (M₂ * M₂.transpose) := by
    have h := integral_dot_mulVec μ M₂ M₂ b₂ b₂ hmem₂ hmem₂ _ hMoment₂
    simp only [diag_sum_eq] at h
    exact h
  have hMain : ρ_g = ρ_b * tau M₁ M₂ := by
    have hProd : (σ₁ ^ 2 * Matrix.trace (M₁ * M₁.transpose))
          * (σ₂ ^ 2 * Matrix.trace (M₂ * M₂.transpose))
        = (σ₁ * σ₂) ^ 2 *
          (Matrix.trace (M₁ * M₁.transpose) * Matrix.trace (M₂ * M₂.transpose)) := by
      ring
    have hSqrt : Real.sqrt ((σ₁ ^ 2 * Matrix.trace (M₁ * M₁.transpose))
          * (σ₂ ^ 2 * Matrix.trace (M₂ * M₂.transpose)))
        = (σ₁ * σ₂) *
          Real.sqrt (Matrix.trace (M₁ * M₁.transpose) * Matrix.trace (M₂ * M₂.transpose)) := by
      rw [hProd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (mul_pos hσ₁ hσ₂))]
    have hσne : σ₁ * σ₂ ≠ 0 := ne_of_gt (mul_pos hσ₁ hσ₂)
    have hSne : Real.sqrt
          (Matrix.trace (M₁ * M₁.transpose) * Matrix.trace (M₂ * M₂.transpose)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (mul_pos hT₁ hT₂))
    have hρ : ρ_g = (∫ ω, dotProduct (g₁ ω) (g₂ ω) ∂μ) /
        Real.sqrt ((∫ ω, dotProduct (g₁ ω) (g₁ ω) ∂μ) * (∫ ω, dotProduct (g₂ ω) (g₂ ω) ∂μ)) := rfl
    rw [hρ, hI12, hI11, hI22, hSqrt]
    unfold tau
    field_simp
  refine ⟨hMain, ?_, tau_abs_le_one M₁ M₂, ?_, ?_⟩
  · intro hTau
    rw [hMain]
    exact mul_div_cancel_right₀ ρ_b hTau
  · intro hEq
    have hTau : tau M₁ M₂ = 1 := by
      rw [← hEq]
      exact tau_self hM₁
    refine ⟨hTau, ?_, ?_⟩
    · rw [hMain, hTau, mul_one]
    · intro ρHat_g
      rw [hTau, div_one]
  · intro SHat₁ SHat₂ hInvH₁ hInvH₂ MHat₁ MHat₂ hTauH
    refine ⟨tau_abs_le_one MHat₁ MHat₂, ?_⟩
    intro ρHat_g ρHat_b
    have hMul : ρHat_b * tau MHat₁ MHat₂ = ρHat_g := div_mul_cancel₀ _ hTauH
    refine ⟨hMul, ?_, ?_⟩
    · have hle : |tau MHat₁ MHat₂| ≤ 1 := tau_abs_le_one MHat₁ MHat₂
      have hEq : |ρHat_g| = |tau MHat₁ MHat₂| * |ρHat_b| := by
        rw [← hMul, abs_mul]
        exact mul_comm _ _
      calc |ρHat_g| = |tau MHat₁ MHat₂| * |ρHat_b| := hEq
        _ ≤ 1 * |ρHat_b| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        _ = |ρHat_b| := one_mul _
    · intro hEq
      have hM : MHat₁ ≠ 0 := fun hZero => hTauH (tau_eq_zero_of_left_eq_zero MHat₂ hZero)
      have hTau : tau MHat₁ MHat₂ = 1 := by
        rw [← hEq]
        exact tau_self hM
      have hρb : ρHat_b = ρHat_g / tau MHat₁ MHat₂ := rfl
      rw [hρb, hTau, div_one]

end WantedExt.Biology.LDCorrectionWanted
