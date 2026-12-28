/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.BayesianGReX

/-!
# Posterior prediction with one cis and one trans SNP

The two reference samples have opposite genotypes and expression. The test sample
contrasts the two effects, with twice the weight on the cis effect.
-/

open MeasureTheory ProbabilityTheory WantedExt.Biology.BayesianGReXWanted
open scoped NNReal

private def design : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![-1, -2]]

private def observed : Fin 2 → ℝ := ![3, -3]

private def testRow : Fin 1 → Fin 2 → ℝ := fun _ => ![2, -1]

private def cis : Fin 2 → Bool := ![true, false]

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Ω → Hyperparameters) (γ : Ω → Fin 2 → Bool) (β : Ω → Fin 2 → ℝ)
    (hH : Measurable H) (hγ : Measurable γ) (hβ : Measurable β)
    (hBeta : ∀ c, P.map (fun ω => (H ω).1 c : Ω → ℝ) = betaMeasure 2 3)
    (hIG : ∀ c, P.map (fun ω => (H ω).2 c : Ω → ℝ) = invGammaMeasure 3 2)
    (hLatent : ∀ᵐ θ ∂P.map H,
      condDistrib (fun ω => (γ ω, β ω)) H P θ = latentPrior cis 1 θ)
    (hMean : ∀ i, Integrable (fun ω => β ω i)
      ((posterior P design observed 1 γ β).restrict {ω | γ ω i = true})) :
    let ν := posterior P design observed 1 γ β
    (∀ᵐ θ ∂P.map H, condDistrib (fun ω => effects (γ ω) (β ω)) H P θ =
      Measure.pi ![spikeSlab θ true 1, spikeSlab θ false 1]) ∧
    samplingLaw design ![1, 1] 1 =
      (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)).withDensity
        (fun y => gaussianPDF 3 1 (y 0) * gaussianPDF (-3) 1 (y 1)) ∧
    ν Set.univ = 1 ∧
    ∃ q : Fin 2 → unitInterval, (∀ i, (q i : ℝ) = posteriorInclusionProbability ν γ i) ∧
      (∀ i, (∫ ω, effects (γ ω) (β ω) i ∂ν) = (q i : ℝ) * posteriorSlabMean ν γ β i) ∧
      2 * (q 0 : ℝ) * posteriorSlabMean ν γ β 0 - (q 1 : ℝ) * posteriorSlabMean ν γ β 1 =
        ∫ ω, 2 * effects (γ ω) (β ω) 0 - effects (γ ω) (β ω) 1 ∂ν := by
  let ν := posterior P design observed 1 γ β
  have model := grex_eq_posteriorMean P 2 2 1 design observed testRow cis ![1, 2] 1
    (fun _ => 1000000) (by intro i; fin_cases i <;> simp [cis])
    (by intro i; fin_cases i <;> norm_num [design, Fin.sum_univ_two])
    (by norm_num [observed, Fin.sum_univ_two]) 1 zero_lt_one
    (fun _ => 2) (fun _ => 3) (fun _ => 3) (fun _ => 2) (by intro c; norm_num)
    H γ β hH hγ hβ hBeta hIG hLatent hMean
  obtain ⟨hlaw, hs, hp, hm, _⟩ := model 0 0
  let q : Fin 2 → unitInterval := fun i =>
    ⟨posteriorInclusionProbability ν γ i, (hm i).1, (hm i).2.1⟩
  refine ⟨?_, ?_, hp.measure_univ, q, fun _ => rfl, fun i => (hm i).2.2, ?_⟩
  · filter_upwards [hlaw] with θ hθ
    rw [hθ]
    exact congrArg Measure.pi (funext fun i => by fin_cases i <;> rfl)
  · rw [hs]
    norm_num [linearPredictor, design, Fin.sum_univ_two, Fin.prod_univ_two]
  · have hj := (model q (posteriorSlabMean ν γ β)).2.2.2.2 (fun _ => ⟨rfl, rfl⟩) 0
    simpa [grex, linearPredictor, testRow, Fin.sum_univ_two, sub_eq_add_neg] using hj
