/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.TwoRiskBernoulliIndividualModel
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum

/-!
# Tests for the two-risk Bernoulli individual model

Independent benefits are uniform on `{1, 3}`. An independent indicator vector has cell
probabilities `2/5`, `1/10`, `1/5`, and `3/10`, so its indicators are dependent.
`DomainsTest.Economics.TwoRiskBernoulliIndividualModel.model_conclusions` applies the model
formula to compute both means, both variances, covariance, and survival at strict endpoints.

Source: J. Cai and K. S. Tan, "Optimal retention for a stop-loss reinsurance under the VaR
and CTE risk measures", *ASTIN Bulletin* 37(1):93–112 (2007), Section 4.3, model (4.4)
and Example 4.3 (the source calls the joint probabilities `a`, `b`, `c`, `d`).
https://doi.org/10.2143/AST.37.1.2020800
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DomainsTest.Economics.TwoRiskBernoulliIndividualModel

private noncomputable def uniformTwo : Measure (Fin 2) := (1 / (2 : ℝ≥0∞)) • Measure.count
private noncomputable def uniformTen : Measure (Fin 10) := (1 / (10 : ℝ≥0∞)) • Measure.count

local instance : IsProbabilityMeasure uniformTwo where
  measure_univ := by
    norm_num [uniformTwo, smul_apply, Measure.count_univ]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

local instance : IsProbabilityMeasure uniformTen where
  measure_univ := by
    norm_num [uniformTen, smul_apply, Measure.count_univ]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private noncomputable def model : Measure ((Fin 2 × Fin 2) × Fin 10) :=
  (uniformTwo.prod uniformTwo).prod uniformTen

local instance : IsProbabilityMeasure model := by unfold model; infer_instance

private def benefit (i : Fin 2) : ℝ := if i = 0 then 1 else 3
private def firstIndicator (i : Fin 10) : ℝ := if i.val < 5 then 1 else 0
private def secondIndicator (i : Fin 10) : ℝ :=
  if i.val < 4 ∨ (5 ≤ i.val ∧ i.val < 7) then 1 else 0
private def B₁ (ω : (Fin 2 × Fin 2) × Fin 10) : ℝ := benefit ω.1.1
private def B₂ (ω : (Fin 2 × Fin 2) × Fin 10) : ℝ := benefit ω.1.2
private def I₁ (ω : (Fin 2 × Fin 2) × Fin 10) : ℝ := firstIndicator ω.2
private def I₂ (ω : (Fin 2 × Fin 2) × Fin 10) : ℝ := secondIndicator ω.2

private lemma lift_indep {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : α → γ) (g : α → δ)
    (hf : Measurable f) (hg : Measurable g) (hi : IndepFun f g μ) :
    IndepFun (fun ω : α × β => f ω.1) (fun ω => g ω.1) (μ.prod ν) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map (hf.comp measurable_fst).aemeasurable
    (hg.comp measurable_fst).aemeasurable).2
  change Measure.map ((fun a => (f a, g a)) ∘ Prod.fst) (μ.prod ν) =
    (Measure.map (f ∘ Prod.fst) (μ.prod ν)).prod
      (Measure.map (g ∘ Prod.fst) (μ.prod ν))
  rw [← Measure.map_map (hf.prodMk hg) measurable_fst,
    ← Measure.map_map hf measurable_fst, ← Measure.map_map hg measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul]
  exact hi.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable

private lemma benefit_laws :
    IndepFun B₁ B₂ model ∧ IdentDistrib B₁ B₂ model model := by
  have hb : Measurable benefit := measurable_of_finite _
  have hi := indepFun_prod (μ := uniformTwo) (ν := uniformTwo) hb hb
  refine ⟨lift_indep _ uniformTen _ _ (hb.comp measurable_fst)
    (hb.comp measurable_snd) hi, ?_⟩
  refine ⟨(measurable_of_finite B₁).aemeasurable, (measurable_of_finite B₂).aemeasurable, ?_⟩
  change Measure.map ((benefit ∘ Prod.fst) ∘ Prod.fst)
    ((uniformTwo.prod uniformTwo).prod uniformTen) =
    Measure.map ((benefit ∘ Prod.snd) ∘ Prod.fst)
      ((uniformTwo.prod uniformTwo).prod uniformTen)
  rw [← Measure.map_map (hb.comp measurable_fst) measurable_fst,
    ← Measure.map_map (hb.comp measurable_snd) measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul,
    ← Measure.map_map hb measurable_fst, ← Measure.map_map hb measurable_snd,
    Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul]

private lemma vector_indep :
    IndepFun (fun ω => (B₁ ω, B₂ ω)) (fun ω => (I₁ ω, I₂ ω)) model :=
  indepFun_prod (measurable_of_finite (fun z : Fin 2 × Fin 2 =>
    (benefit z.1, benefit z.2)))
    (measurable_of_finite (fun z : Fin 10 => (firstIndicator z, secondIndicator z)))

private lemma integral_model (f : (Fin 2 × Fin 2) × Fin 10 → ℝ) :
    (∫ ω, f ω ∂model) =
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 10, f ((i, j), k)) / 40 := by
  rw [model, integral_prod _ ((MemLp.of_discrete (p := 2) :
    MemLp f 2 model).integrable (by norm_num))]
  rw [integral_prod _ ((MemLp.of_discrete (p := 2)).integrable (by norm_num))]
  simp only [uniformTwo, uniformTen, integral_smul_measure, integral_count]
  norm_num
  ring

open scoped Classical in
private lemma probability_model (s : Set ((Fin 2 × Fin 2) × Fin 10)) :
    model.real s = (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 10,
      if ((i, j), k) ∈ s then (1 : ℝ) else 0) / 40 := by
  classical
  rw [← integral_indicator_one (s.toFinite.measurableSet), integral_model]
  rfl

private lemma model_conclusions :
    (∫ ω, I₁ ω * B₁ ω ∂model) = 1 ∧
    (∫ ω, I₂ ω * B₂ ω ∂model) = 6 / 5 ∧
    variance (fun ω => I₁ ω * B₁ ω) model = 3 / 2 ∧
    variance (fun ω => I₂ ω * B₂ ω) model = 39 / 25 ∧
    covariance (fun ω => I₁ ω * B₁ ω) (fun ω => I₂ ω * B₂ ω) model = 2 / 5 ∧
    (∀ x ∈ ([0, 1, 2, 3, 4, 6] : List ℝ),
      model.real {ω | x < I₁ ω * B₁ ω + I₂ ω * B₂ ω} =
        if x = 0 then 7 / 10 else if x = 1 then 11 / 20 else if x = 2 then 9 / 20
        else if x = 3 then 3 / 10 else if x = 4 then 1 / 10 else 0) := by
  have hm : (∫ ω, B₁ ω ∂model) = 2 := by
    norm_num [integral_model, Fin.sum_univ_succ, B₁, benefit]
  have hv : variance B₁ model = 1 := by
    rw [variance_eq_sub (MemLp.of_discrete (p := 2)), hm]
    change (∫ ω, B₁ ω ^ 2 ∂model) - 2 ^ 2 = 1
    norm_num [integral_model, Fin.sum_univ_succ, B₁, benefit]
  have h := Domains.Economics.TwoRiskBernoulliIndividualModel.twoRiskBernoulliIndividualModel
    model B₁ B₂ I₁ I₂ (fun x => cdf (Measure.map B₁ model) x)
    2 1 (2 / 5) (1 / 10) (1 / 5) (3 / 10)
    (measurable_of_finite _) (measurable_of_finite _)
    (measurable_of_finite _) (measurable_of_finite _)
    (.of_forall fun ω => by simp [B₁, benefit]; split <;> norm_num)
    (.of_forall fun ω => by simp [B₂, benefit]; split <;> norm_num)
    (.of_forall fun ω => by unfold I₁ firstIndicator; split <;> simp)
    (.of_forall fun ω => by unfold I₂ secondIndicator; split <;> simp)
    benefit_laws.1 benefit_laws.2 vector_indep MemLp.of_discrete (fun _ => rfl) hm hv
    (by simp only [probability_model, Fin.sum_univ_succ]
        norm_num [I₁, I₂, firstIndicator, secondIndicator])
    (by simp only [probability_model, Fin.sum_univ_succ]
        norm_num [I₁, I₂, firstIndicator, secondIndicator])
    (by simp only [probability_model, Fin.sum_univ_succ]
        norm_num [I₁, I₂, firstIndicator, secondIndicator])
    (by simp only [probability_model, Fin.sum_univ_succ]
        norm_num [I₁, I₂, firstIndicator, secondIndicator])
  obtain ⟨htail, hm₁, hm₂, hv₁, hv₂, hc⟩ := h
  dsimp only at htail
  refine ⟨by norm_num at hm₁ ⊢; exact hm₁,
    by norm_num at hm₂ ⊢; exact hm₂,
    by norm_num at hv₁ ⊢; exact hv₁,
    by norm_num at hv₂ ⊢; exact hv₂,
    by norm_num at hc ⊢; exact hc, ?_⟩
  intro x hx
  have hCDF : cdf (Measure.map B₁ model) x = model.real {ω | B₁ ω ≤ x} := by
    rw [cdf_eq_real, measureReal_def, Measure.map_apply (measurable_of_finite _) measurableSet_Iic]
    rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [htail _ (by norm_num), hCDF] <;>
    simp only [probability_model, Fin.sum_univ_succ] <;> norm_num [B₁, B₂, benefit]

example : covariance (fun ω => I₁ ω * B₁ ω) (fun ω => I₂ ω * B₂ ω) model ≠ 0 := by
  rw [model_conclusions.2.2.2.2.1]
  norm_num

end DomainsTest.Economics.TwoRiskBernoulliIndividualModel
