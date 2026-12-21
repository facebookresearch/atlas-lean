/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.SeegerPACBayes

/-!
# Tests for Seeger's PAC-Bayes-kl bound

Hypotheses and labels are Booleans, the loss is the 0-1 loss and the sample has ten examples,
with `δ = 1/10`. The posterior bound is applied at the posterior `Q = P`, whose divergence from
the prior is `0`, and the point-mass bound at the hypothesis `true` under the fair-coin prior,
whose mass `1/2` contributes `log 2`.

The general form is applied at `δ = 11 e^{-t}` for every real `t`, so that `δ ≥ 1` when
`t ≤ log 11`, and to threshold classifiers on the real line, which is not countable; the source's
form takes neither input.
-/

open MeasureTheory ProbabilityTheory
open InformationTheory (klDiv)
open scoped ENNReal
open MathlibExt.Probability.PACBayes CSLibExt.MachineLearning.GeneralizationBounds

namespace SeegerPACBayesTests

/-- The 0-1 loss of the prediction `θ` on the label `z`. -/
private def miss (θ z : Bool) : ℝ := if θ = z then 0 else 1

private theorem miss_binary (θ z : Bool) : miss θ z = 0 ∨ miss θ z = 1 := by
  unfold miss
  split_ifs <;> simp

private theorem measurable_miss : Measurable (Function.uncurry miss) := measurable_of_countable _

private noncomputable abbrev coin : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

-- For every prior and data law: outside an event of probability at most `1/10`, the prior's
-- average risks satisfy `kl(E_P L_S ‖ E_P L_D) ≤ log 110 / 10`.
example (P D : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure D] :
    (Measure.pi fun _ : Fin 10 => D)
      {S | ¬ ∃ q p : unitInterval, (q : ℝ) = ∫ θ, empiricalRisk miss S θ ∂P ∧
        (p : ℝ) = ∫ θ, risk miss D θ ∂P ∧
        MathlibExt.InformationTheory.binaryRelativeEntropy q p ≤
          ENNReal.ofReal (Real.log 110 / 10)} ≤ ENNReal.ofReal (1 / 10) := by
  have h := seeger_pacBayes_kl P D miss measurable_miss miss_binary 10 (1 / 10) (by norm_num)
    (by norm_num)
  refine le_trans (measure_mono fun S hS => ?_) h
  rw [Set.mem_ofPred_eq] at hS ⊢
  refine fun hgood => hS ?_
  obtain ⟨q, p, hq, hp, hkl⟩ := hgood.1 P inferInstance (by simp [InformationTheory.klDiv_self])
  refine ⟨q, p, hq, hp, hkl.trans_eq ?_⟩
  rw [InformationTheory.klDiv_self]
  norm_num

-- Under the fair-coin prior: outside an event of probability at most `1/10`, the hypothesis
-- `true` satisfies `kl(L_S true ‖ L_D true) ≤ (log 2 + log 110) / 10`.
example (D : Measure Bool) [IsProbabilityMeasure D] :
    (Measure.pi fun _ : Fin 10 => D)
      {S | ¬ ∃ q p : unitInterval, (q : ℝ) = empiricalRisk miss S true ∧
        (p : ℝ) = risk miss D true ∧
        MathlibExt.InformationTheory.binaryRelativeEntropy q p ≤
          ENNReal.ofReal ((Real.log 2 + Real.log 110) / 10)} ≤ ENNReal.ofReal (1 / 10) := by
  have h := seeger_pacBayes_kl coin D miss measurable_miss miss_binary 10 (1 / 10)
    (by norm_num) (by norm_num)
  refine le_trans (measure_mono fun S hS => ?_) h
  rw [Set.mem_ofPred_eq] at hS ⊢
  refine fun hgood => hS ?_
  have hmass : coin {true} = ENNReal.ofReal (1 / 2) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
  obtain ⟨q, p, hq, hp, hkl⟩ :=
    hgood.2 inferInstance (fun _ => .of_discrete) true (by rw [hmass]; norm_num)
  refine ⟨q, p, hq, hp, hkl.trans_eq ?_⟩
  rw [hmass, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

-- The general form at `δ = 11 e^{-t}`: for every real `t`, outside an event of probability at
-- most `11 e^{-t}`, the prior's average risks satisfy `kl(E_P L_S ‖ E_P L_D) ≤ t / 10`.
example (P D : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure D] (t : ℝ) :
    (Measure.pi fun _ : Fin 10 => D)
      {S | ¬ ∃ q p : unitInterval, (q : ℝ) = ∫ θ, empiricalRisk miss S θ ∂P ∧
        (p : ℝ) = ∫ θ, risk miss D θ ∂P ∧
        MathlibExt.InformationTheory.binaryRelativeEntropy q p ≤ ENNReal.ofReal (t / 10)} ≤
      ENNReal.ofReal (11 * Real.exp (-t)) := by
  have h := seeger_pacBayes_kl_of_pos P D miss measurable_miss miss_binary 10
    (11 * Real.exp (-t)) (by positivity)
  refine le_trans (measure_mono fun S hS => ?_) h
  rw [Set.mem_ofPred_eq] at hS ⊢
  refine fun hgood => hS ?_
  obtain ⟨q, p, hq, hp, hkl⟩ := hgood.1 P inferInstance (by simp [InformationTheory.klDiv_self])
  refine ⟨q, p, hq, hp, hkl.trans_eq ?_⟩
  have hexp : (((10 : ℕ) : ℝ) + 1) / (11 * Real.exp (-t)) = Real.exp t := by
    rw [Real.exp_neg]
    field_simp
    norm_num
  rw [InformationTheory.klDiv_self, hexp, Real.log_exp]
  norm_num

/-- The 0-1 loss, on the label `z`, of the threshold classifier `θ`, which predicts `true`
exactly when `0 < θ`. -/
private noncomputable def thresholdMiss (θ : ℝ) (z : Bool) : ℝ := miss (decide (0 < θ)) z

private theorem thresholdMiss_binary (θ : ℝ) (z : Bool) :
    thresholdMiss θ z = 0 ∨ thresholdMiss θ z = 1 :=
  miss_binary _ _

private theorem measurable_thresholdMiss : Measurable (Function.uncurry thresholdMiss) :=
  measurable_from_prod_countable_left fun z =>
    (measurable_of_countable fun b => miss b z).comp <| measurable_to_bool <| by
      convert measurableSet_Ioi (a := (0 : ℝ)) using 1
      ext θ
      simp

/-- The prior with mass `1/2` at each of the thresholds `1` and `0`. -/
private noncomputable abbrev thresholdPrior : Measure ℝ :=
  bernoulliMeasure 1 0 ⟨1 / 2, by constructor <;> norm_num⟩

-- The general form on the real line, which is not countable: under `thresholdPrior`, outside an
-- event of probability at most `1/10`, the threshold `1` satisfies
-- `kl(L_S 1 ‖ L_D 1) ≤ (log 2 + log 110) / 10`.
example (D : Measure Bool) [IsProbabilityMeasure D] :
    (Measure.pi fun _ : Fin 10 => D)
      {S | ¬ ∃ q p : unitInterval, (q : ℝ) = empiricalRisk thresholdMiss S 1 ∧
        (p : ℝ) = risk thresholdMiss D 1 ∧
        MathlibExt.InformationTheory.binaryRelativeEntropy q p ≤
          ENNReal.ofReal ((Real.log 2 + Real.log 110) / 10)} ≤ ENNReal.ofReal (1 / 10) := by
  have h := seeger_pacBayes_kl_of_pos thresholdPrior D thresholdMiss measurable_thresholdMiss
    thresholdMiss_binary 10 (1 / 10) (by norm_num)
  refine le_trans (measure_mono fun S hS => ?_) h
  rw [Set.mem_ofPred_eq] at hS ⊢
  refine fun hgood => hS ?_
  have hmass : thresholdPrior {1} = ENNReal.ofReal (1 / 2) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton 1) rfl (by norm_num),
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
  obtain ⟨q, p, hq, hp, hkl⟩ := hgood.2 1 (by rw [hmass]; norm_num)
  refine ⟨q, p, hq, hp, hkl.trans_eq ?_⟩
  rw [hmass, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/--
info: 'MathlibExt.Probability.PACBayes.seeger_pacBayes_kl_of_pos' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms seeger_pacBayes_kl_of_pos

/--
info: 'MathlibExt.Probability.PACBayes.seeger_pacBayes_kl' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms seeger_pacBayes_kl

end SeegerPACBayesTests
