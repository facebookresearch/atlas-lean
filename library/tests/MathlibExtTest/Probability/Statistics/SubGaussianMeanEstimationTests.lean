/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.SubGaussianMeanEstimation

/-!
# Tests for sub-Gaussian mean estimation

Specialize the guarantee to the product law and check its strict failure event at zero covariance.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics
open MathlibExt.Probability.Finance.PortfolioVariance (covMatrix)
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} {δ C : ℝ}

-- Under the product law the sample is the identity, and the matrix norm is the ℓ² operator norm.
example {laws : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))}
    {T : ℝ → (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (h : IsSubGaussianMeanEstimator laws δ C T) {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ laws) :
    let S := covMatrix P.toMeasure (fun (i : Fin d) x => x i)
    (Measure.pi fun _ : Fin n => P.toMeasure).real
      {x | ‖T δ x - ∫ y, y ∂P.toMeasure‖ >
        C * (Real.sqrt (S.trace / n) + Real.sqrt (‖S‖ * Real.log (1 / δ) / n))} ≤ δ := by
  obtain ⟨-, -, -, -, -, -, htail⟩ := h
  let laws' := fun _ : Fin n => P.toMeasure
  refine htail P hP (Measure.pi laws').toProbabilityMeasure (fun i x => x i) ?_ ?_
  · exact iIndepFun_pi (μ := laws') (X := fun _ => id) (fun _ => aemeasurable_id)
  · intro i
    exact ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id,
      (measurePreserving_eval laws' i).map_eq.trans Measure.map_id.symm⟩

-- The only constant output allowed at this δ for a point mass is the point itself.
example (hd : 0 < d) (hδ : δ ∈ Set.Ioo 0 1) (hC : 0 < C)
    (x : EuclideanSpace ℝ (Fin d)) (a : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsSubGaussianMeanEstimator (n := 1) {(Measure.dirac x).toProbabilityMeasure} δ C
      (fun ε _ => a ε) ↔ a δ = x := by
  have hcov : covMatrix (Measure.dirac x) (fun (i : Fin d) y => y i) = 0 := by
    ext i j
    simp [covMatrix, covariance]
  constructor
  · rintro ⟨-, -, -, -, -, -, htail⟩
    have h := htail _ (Set.mem_singleton _) (Measure.dirac x).toProbabilityMeasure
      (fun _ => id) iIndepFun.of_subsingleton (fun _ => IdentDistrib.refl aemeasurable_id)
    by_contra hne
    exact hδ.2.not_ge (by simpa [hcov, norm_sub_pos_iff.mpr hne] using h)
  · intro ha
    refine ⟨hd, zero_lt_one, hδ, hC, measurable_const, ?_, ?_⟩
    · intro P hP
      obtain rfl := Set.mem_singleton_iff.mp hP
      exact memLp_dirac (by simp)
    · intro P hP
      obtain rfl := Set.mem_singleton_iff.mp hP
      simp [ha, hcov, hδ.1.le]

-- The empty class makes the tail condition vacuous, but does not relax the parameter ranges.
example : IsSubGaussianMeanEstimator (d := d) (n := n) ∅ δ C (fun _ _ => 0) ↔
    0 < d ∧ 0 < n ∧ δ ∈ Set.Ioo 0 1 ∧ 0 < C := by
  simp [IsSubGaussianMeanEstimator]
