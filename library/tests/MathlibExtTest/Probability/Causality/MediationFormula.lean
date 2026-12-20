/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Causality.MediationFormula
import MathlibExt.Probability.Causality.Standardization
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.FinCases

/-! A positive-support interaction example distinguishes the two indirect-effect conventions.
An indiscrete-exposure counterexample shows why measurable singletons matter. -/

namespace MathlibExtTest.Probability.Causality.MediationFormula

open MeasureTheory ProbabilityTheory WantedExt.Probability.Statistics.MediationFormulaWanted
open MathlibExt.Probability.Causality (mediation_formula)
open scoped ENNReal

private noncomputable def uniform (n : ℕ) : Measure (Fin n) := Measure.uniformOfFinset Finset.univ

private instance (n : ℕ) [NeZero n] : IsProbabilityMeasure (uniform n) := ⟨by
  rw [uniform, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.div_self (by exact_mod_cast NeZero.ne n) (ENNReal.natCast_ne_top n)⟩

private theorem uniform_singleton {n : ℕ} (i : Fin n) : uniform n {i} = (n : ℝ≥0∞)⁻¹ := by
  simp [uniform]

private abbrev Ω := Fin 2 × Fin 3

private noncomputable def μ : Measure Ω := (uniform 2).prod (uniform 3)

private instance : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
  ((uniform 2).prod (uniform 3)))

private def X : Ω → Fin 2 := Prod.fst
private def Z : Ω → Fin 1 := fun _ => 0
private def M (x : Fin 2) (ω : Ω) : Fin 2 := if ω.2 = 0 then 1 - x else x
private def Y (x m : Fin 2) (_ : Ω) : ℝ := if x = 1 ∧ m = 1 then 1 else 0

private theorem zCell (z : Fin 1) : Z ⁻¹' {z} = Set.univ := by
  rw [Subsingleton.elim z 0]
  ext ω
  simp [Z]

private theorem positive (x m : Fin 2) (z : Fin 1) :
    0 < μ.real (X ⁻¹' {x} ∩ observedMediator X M ⁻¹' {m} ∩ Z ⁻¹' {z}) := by
  let u : Fin 3 := if x = m then 1 else 0
  have hm : M x (x, u) = m := by
    fin_cases x <;> fin_cases m <;> decide
  have hsub : ({(x, u)} : Set Ω) ⊆
      X ⁻¹' {x} ∩ observedMediator X M ⁻¹' {m} ∩ Z ⁻¹' {z} := by
    intro ω hω
    rw [Set.mem_singleton_iff] at hω
    subst ω
    simp [X, observedMediator, hm, zCell]
  have hpos : 0 < μ.real {(x, u)} := by
    rw [← Set.singleton_prod_singleton, Measure.real, μ, Measure.prod_prod,
      uniform_singleton, uniform_singleton]
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]
  exact hpos.trans_le (measureReal_mono hsub)

private theorem nested_test (x x' : Fin 2) : nestedMean μ M Y x x' =
    ∑ u : Fin 3, (1 / 3 : ℝ) * Y x (M x' (0, u)) (0, u) := by
  let g : Fin 3 → ℝ := fun u => Y x (M x' (0, u)) (0, u)
  have hfun : (fun ω => Y x (M x' ω) ω) = fun ω => (1 : ℝ) * g ω.2 := by
    funext ω
    simp only [one_mul]
    rfl
  have hgi : Integrable g (uniform 3) :=
    integrableOn_univ.1 (IntegrableOn.of_finite (Set.toFinite _))
  rw [nestedMean, hfun, μ, integral_prod_mul (fun _ : Fin 2 => (1 : ℝ)) g,
    integral_const, show (uniform 2).real Set.univ = 1 by simp [Measure.real],
    one_smul, one_mul, integral_fintype hgi]
  simp [g, Measure.real, uniform_singleton, ENNReal.toReal_inv, div_eq_mul_inv]

-- The observed direct and indirect contrasts both equal 1/3 and sum to the total effect 2/3.
example :
    (∑ z : Fin 1, ∑ m : Fin 2,
      (condMeanOutcome μ X M Y Z 1 m z - condMeanOutcome μ X M Y Z 0 m z) *
        condProbMediator μ X M Z m 0 z * μ.real (Z ⁻¹' {z})) = 1 / 3 ∧
    (∑ z : Fin 1, ∑ m : Fin 2, condMeanOutcome μ X M Y Z 1 m z *
      (condProbMediator μ X M Z m 1 z - condProbMediator μ X M Z m 0 z) *
        μ.real (Z ⁻¹' {z})) = 1 / 3 := by
  have hXM (x : Fin 2) (z : Fin 1) : IndepFun (M x) X (μ[|Z ⁻¹' {z}]) := by
    rw [zCell, cond_univ]
    exact (indepFun_prod (X := id) (Y := fun u : Fin 3 => M x (0, u))
      (μ := uniform 2) (ν := uniform 3) measurable_id Measurable.of_discrete).symm
  have h := mediation_formula μ X Z M Y Measurable.of_discrete Measurable.of_discrete
    (fun _ => Measurable.of_discrete) (fun _ _ => Measurable.of_discrete) 1
    (fun x m ω => by by_cases h : x = 1 ∧ m = 1 <;> simp [Y, h]) positive
    (fun _ _ _ => indepFun_const_left _ _) (fun _ _ _ => indepFun_const_left _ _) hXM
    (fun _ _ _ _ => indepFun_const_left _ _) 0 1
  rw [← h.1, ← h.2]
  norm_num [nested_test, Fin.sum_univ_three, M, Y]

-- Holding exposure at 0 (Pearl's forward contrast) instead would give zero.
example : nestedMean μ M Y 0 1 - nestedMean μ M Y 0 0 = 0 := by
  norm_num [nested_test, M, Y]

section IndiscreteExposure

private abbrev Bit := Fin 2

private def bitX : Bit → Fin 2 := id
private def bitZ : Bit → Fin 1 := fun _ => 0
private def bitM (_ : Fin 2) (_ : Bit) : Fin 1 := 0
private def bitY (x : Fin 2) (_ : Fin 1) (ω : Bit) : ℝ :=
  if x = 1 ∧ ω = 1 then 1 else 0

private noncomputable def ν : Measure Bit := uniform 2

private instance : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (uniform 2))

private theorem bitZ_cell (z : Fin 1) : bitZ ⁻¹' {z} = Set.univ := by
  rw [Subsingleton.elim z 0]
  ext ω
  simp [bitZ]

private theorem bitM_cell (m : Fin 1) : observedMediator bitX bitM ⁻¹' {m} = Set.univ := by
  rw [Subsingleton.elim m 0]
  ext ω
  simp [observedMediator, bitM]

private theorem bitMass (x : Bit) : ν.real {x} = 1 / 2 := by
  rw [ν, Measure.real, uniform_singleton]
  norm_num [ENNReal.toReal_inv]

-- Instantiate the old hypotheses with the bottom σ-algebra on the exposure codomain,
-- but the usual discrete σ-algebra on the sample space (the underlying types coincide).
example :
    Measurable[inferInstance, ⊥] bitX ∧ Measurable bitZ ∧
    (∀ x, Measurable (bitM x)) ∧ (∀ x m, Measurable (bitY x m)) ∧
    (∀ x m ω, |bitY x m ω| ≤ 1) ∧
    (∀ x m z, 0 < ν.real (bitX ⁻¹' {x} ∩ observedMediator bitX bitM ⁻¹' {m} ∩ bitZ ⁻¹' {z})) ∧
    (∀ x m z, @IndepFun Bit ℝ (Fin 2) inferInstance inferInstance ⊥
      (bitY x m) bitX (ν[|bitZ ⁻¹' {z}])) ∧
    (∀ x m z, IndepFun (bitY x m) (bitM x) (ν[|bitX ⁻¹' {x} ∩ bitZ ⁻¹' {z}])) ∧
    (∀ x z, @IndepFun Bit (Fin 1) (Fin 2) inferInstance inferInstance ⊥
      (bitM x) bitX (ν[|bitZ ⁻¹' {z}])) ∧
    (∀ x x' m z, IndepFun (bitY x m) (bitM x') (ν[|bitZ ⁻¹' {z}])) := by
  refine ⟨?_, measurable_const, fun _ => measurable_const,
    fun _ _ => Measurable.of_discrete, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl <;> simp
  · intro x m ω
    by_cases h : x = 1 ∧ ω = 1 <;> simp [bitY, h]
  · intro x m z
    rw [bitM_cell, bitZ_cell, Set.inter_univ, Set.inter_univ]
    change 0 < ν.real {x}
    norm_num [bitMass]
  · intro x m z
    rw [bitZ_cell, cond_univ]
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro s t _ ht
    rcases MeasurableSpace.measurableSet_bot_iff.mp ht with rfl | rfl <;> simp
  · intro x m z
    exact indepFun_const_right _ _
  · intro x z
    exact indepFun_const_left _ _
  · intro x x' m z
    exact indepFun_const_right _ _

-- The old NDE equality fails: the nested contrast is 1/2, but its observed formula is 1.
example :
    nestedMean ν bitM bitY 1 0 - nestedMean ν bitM bitY 0 0 ≠
      ∑ z : Fin 1, ∑ m : Fin 1,
        (condMeanOutcome ν bitX bitM bitY bitZ 1 m z -
          condMeanOutcome ν bitX bitM bitY bitZ 0 m z) *
        condProbMediator ν bitX bitM bitZ m 0 z * ν.real (bitZ ⁻¹' {z}) := by
  have hn (x : Fin 2) : nestedMean ν bitM bitY x 0 = ∑ ω : Bit, (1 / 2 : ℝ) * bitY x 0 ω := by
    unfold nestedMean bitM
    rw [integral_fintype (integrableOn_univ.1 (IntegrableOn.of_finite (Set.toFinite _)))]
    simp [bitMass, smul_eq_mul]
  have hc (x : Fin 2) : condMeanOutcome ν bitX bitM bitY bitZ x 0 0 = bitY x 0 x := by
    rw [condMeanOutcome, bitM_cell, bitZ_cell, Set.inter_univ, Set.inter_univ]
    change (∫ ω, observedOutcome bitX bitM bitY ω ∂(ν[|{x}])) = _
    rw [MathlibExt.Probability.Causality.integral_cond_eq_inv_mul, integral_singleton, bitMass]
    norm_num [observedOutcome, observedMediator, bitX, bitM, smul_eq_mul]
    ring
  have hp : condProbMediator ν bitX bitM bitZ 0 0 0 = 1 := by
    simp only [condProbMediator, bitM_cell, bitZ_cell, Set.univ_inter, Set.inter_univ]
    change ν.real {(0 : Bit)} / ν.real {(0 : Bit)} = 1
    norm_num [bitMass]
  rw [Fin.sum_univ_one, Fin.sum_univ_one, hn, hn, hc, hc, hp, bitZ_cell]
  norm_num [Fin.sum_univ_two, bitY, Measure.real]

end IndiscreteExposure

end MathlibExtTest.Probability.Causality.MediationFormula
