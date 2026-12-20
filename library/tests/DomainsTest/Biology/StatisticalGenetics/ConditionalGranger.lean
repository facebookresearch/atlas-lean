/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.ConditionalGranger

/-!
# Conditional Granger corollaries

## Main results

* `DomainsTest.Biology.ConditionalGranger.prediction_change_dichotomy`: with first differences,
  two past lags, and two response coordinates, strict causality is equivalent to a change in
  at least one prediction; vanishing past-Y coefficients preserve all predictions.
* `DomainsTest.Biology.ConditionalGranger.variance_increase_iff`: with one response coordinate,
  first differences and two past lags, strict causality is equivalent to a strict increase
  of restricted residual variance.

Source: C. Zou, C. Ladroue, S. Guo and J. Feng, "Identifying interactions in the time and
frequency domains in local and global networks - A Granger Causality Approach",
BMC Bioinformatics 11, 337 (2010), Methods, conditional Granger causality in the time
domain, Eqs. (1)-(6), https://doi.org/10.1186/1471-2105-11-337.
-/

@[expose] public section

namespace DomainsTest.Biology.ConditionalGranger

open MeasureTheory ProbabilityTheory WantedExt.Biology.ConditionalGrangerWanted

/-- `DomainsTest.Biology.ConditionalGranger.prediction_change_dichotomy` derives strict positivity
and preservation of predictions from the two-coordinate, two-lag first-difference theorem,
under its square-integrability and positive definite full residual covariance hypotheses. -/
public theorem prediction_change_dichotomy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℤ → Fin 2 → Ω → ℝ) (Y Z : ℤ → Fin 1 → Ω → ℝ) (t : ℤ)
    (hX : ∀ s i, MemLp (kthDifference 1 X s i) 2 μ)
    (hY : ∀ s i, MemLp (kthDifference 1 Y s i) 2 μ)
    (hZ : ∀ s i, MemLp (kthDifference 1 Z s i) 2 μ) :
    let U := kthDifference 1 X t
    let W₁ := pastRegressors (fun s => Sum.elim (kthDifference 1 X s) (kthDifference 1 Z s)) 2 t
    let W₃ := pastRegressors (fun s => Sum.elim (kthDifference 1 X s)
      (Sum.elim (kthDifference 1 Y s) (kthDifference 1 Z s))) 2 t
    (∃ b₁ b₃, IsLeastSquaresFit μ U W₁ b₁ ∧ IsLeastSquaresFit μ U W₃ b₃) ∧
    ∀ b₁ b₃, IsLeastSquaresFit μ U W₁ b₁ → IsLeastSquaresFit μ U W₃ b₃ →
    let P₁ := fun i => linearPredictor W₁ (b₁ i)
    let P₃ := fun i => linearPredictor W₃ (b₃ i)
    let ε₁ := fun i ω => U i ω - P₁ i ω
    let ε₃ := fun i ω => U i ω - P₃ i ω
    let Sigma₁ : Matrix (Fin 2) (Fin 2) ℝ := fun i j => covariance (ε₁ i) (ε₁ j) μ
    let Sigma₃ : Matrix (Fin 2) (Fin 2) ℝ := fun i j => covariance (ε₃ i) (ε₃ j) μ
    Sigma₃.PosDef →
    let F := conditionalGranger μ ε₁ ε₃
    (Sigma₁ - Sigma₃).PosSemidef ∧
      (F = 0 ↔ ∀ i, P₁ i =ᵐ[μ] P₃ i) ∧
      (0 < F ↔ ∃ i, ¬ P₁ i =ᵐ[μ] P₃ i) ∧
      ((∀ (i : Fin 2) (l : Fin 2) (j : Fin 1),
        (b₃ i).2 (l, Sum.inr (Sum.inl j)) = 0) → ∀ i, P₁ i =ᵐ[μ] P₃ i) := by
  classical
  intro U W₁ W₃
  have h := conditional_granger_properties μ X Y Z 1 2 t hX hY hZ
  refine ⟨h.1, ?_⟩
  intro b₁ b₃ hfit₁ hfit₃ P₁ P₃ ε₁ ε₃ Sigma₁ Sigma₃ hSigma₃ F
  have hp := h.2 b₁ b₃ hfit₁ hfit₃ hSigma₃
  refine ⟨hp.1, hp.2.2.1, ?_, fun hYzero => hp.2.2.1.mp (hp.2.2.2.1 hYzero)⟩
  constructor
  · intro hpos
    have hnot : ¬ ∀ i, P₁ i =ᵐ[μ] P₃ i := fun heq => hpos.ne' (hp.2.2.1.mpr heq)
    exact not_forall.mp hnot
  · rintro ⟨i, hi⟩
    apply lt_of_le_of_ne hp.2.1
    intro hz
    exact hi (hp.2.2.1.mp hz.symm i)

/-- `DomainsTest.Biology.ConditionalGranger.variance_increase_iff` characterizes strict causality
by a strict variance increase for a single response, with square-integrable first differences,
two past lags, fitted coefficients, and positive definite full residual covariance. -/
public theorem variance_increase_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y Z : ℤ → Fin 1 → Ω → ℝ) (t : ℤ)
    (hX : ∀ s i, MemLp (kthDifference 1 X s i) 2 μ)
    (hY : ∀ s i, MemLp (kthDifference 1 Y s i) 2 μ)
    (hZ : ∀ s i, MemLp (kthDifference 1 Z s i) 2 μ) :
    let U := kthDifference 1 X t
    let W₁ := pastRegressors (fun s => Sum.elim (kthDifference 1 X s) (kthDifference 1 Z s)) 2 t
    let W₃ := pastRegressors (fun s => Sum.elim (kthDifference 1 X s)
      (Sum.elim (kthDifference 1 Y s) (kthDifference 1 Z s))) 2 t
    ∀ b₁ b₃, IsLeastSquaresFit μ U W₁ b₁ → IsLeastSquaresFit μ U W₃ b₃ →
    let ε₁ := fun i ω => U i ω - linearPredictor W₁ (b₁ i) ω
    let ε₃ := fun i ω => U i ω - linearPredictor W₃ (b₃ i) ω
    Matrix.PosDef (fun i j => covariance (ε₃ i) (ε₃ j) μ) →
    (0 < conditionalGranger μ ε₁ ε₃ ↔ variance (ε₃ 0) μ < variance (ε₁ 0) μ) := by
  intro U W₁ W₃ b₁ b₃ hfit₁ hfit₃ ε₁ ε₃ hSigma₃
  have h := (conditional_granger_properties μ X Y Z 1 2 t hX hY hZ).2
    b₁ b₃ hfit₁ hfit₃ hSigma₃
  have hε₁ : MemLp (ε₁ 0) 2 μ :=
    (hX t 0).sub ((memLp_const (b₁ 0).1).add
      (memLp_finsetSum _ fun j _ => (by
        rcases j with ⟨l, i | z⟩
        · exact (hX _ i).const_mul _
        · exact (hZ _ z).const_mul _)))
  have hε₃ : MemLp (ε₃ 0) 2 μ :=
    (hX t 0).sub ((memLp_const (b₃ 0).1).add
      (memLp_finsetSum _ fun j _ => (by
        rcases j with ⟨l, i | (y | z)⟩
        · exact (hX _ i).const_mul _
        · exact (hY _ y).const_mul _
        · exact (hZ _ z).const_mul _)))
  have hpos : 0 < variance (ε₃ 0) μ := by
    simpa only [covariance_self hε₃.aemeasurable] using hSigma₃.diag_pos (i := 0)
  have hle : variance (ε₃ 0) μ ≤ variance (ε₁ 0) μ := by
    have hd := h.1.diag_nonneg (i := 0)
    change 0 ≤ covariance (ε₁ 0) (ε₁ 0) μ - covariance (ε₃ 0) (ε₃ 0) μ at hd
    rw [covariance_self hε₁.aemeasurable, covariance_self hε₃.aemeasurable] at hd
    exact sub_nonneg.mp hd
  rw [h.2.2.2.2 0 (fun j => Subsingleton.elim j 0),
    Real.log_pos_iff (div_pos (lt_of_lt_of_le hpos hle) hpos).le, one_lt_div hpos]

end DomainsTest.Biology.ConditionalGranger
