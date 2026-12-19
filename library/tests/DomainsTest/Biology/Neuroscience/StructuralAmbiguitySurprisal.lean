/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.StructuralAmbiguitySurprisal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for surprisal under structural ambiguity

Four equally likely structures give the prefix probability `3/4`. Two analyses predict
the next word with probabilities `1` and `1/2`, giving a mixture of `2/3` and posterior
weights `1/2`. An impossible word exercises both infinite-surprisal branches.

The fixtures are
`DomainsTest.Biology.Neuroscience.StructuralAmbiguitySurprisal.law`,
`DomainsTest.Biology.Neuroscience.StructuralAmbiguitySurprisal.yieldWords`, and
`DomainsTest.Biology.Neuroscience.StructuralAmbiguitySurprisal.analyses`.
Their hypotheses are checked by
`DomainsTest.Biology.Neuroscience.StructuralAmbiguitySurprisal.prefix_mass`,
`DomainsTest.Biology.Neuroscience.StructuralAmbiguitySurprisal.continuation_mass`,
`DomainsTest.Biology.Neuroscience.StructuralAmbiguitySurprisal.impossible_mass`,
`DomainsTest.Biology.Neuroscience.StructuralAmbiguitySurprisal.disjoint_analyses`,
`DomainsTest.Biology.Neuroscience.StructuralAmbiguitySurprisal.cover_analyses`, and
`DomainsTest.Biology.Neuroscience.StructuralAmbiguitySurprisal.positive_analyses`.

## Main results

`DomainsTest.Biology.Neuroscience.StructuralAmbiguitySurprisal.next_probability` and
`DomainsTest.Biology.Neuroscience.StructuralAmbiguitySurprisal.positive_case` check
the prefix identities, mixture and both surprisal formulas, with base three in the latter.
`DomainsTest.Biology.Neuroscience.StructuralAmbiguitySurprisal.analysis_predictions`
checks the distinct continuation predictions.
`DomainsTest.Biology.Neuroscience.StructuralAmbiguitySurprisal.posterior_case` checks
Bayes updating, and
`DomainsTest.Biology.Neuroscience.StructuralAmbiguitySurprisal.impossible_case` checks
the zero-probability branches. The tests apply
`WantedExt.Biology.StructuralAmbiguitySurprisalWanted.structuralAmbiguitySurprisal_spec`.

Source: Roger Levy, "Expectation-based syntactic comprehension" (2008), Section 2.1,
https://doi.org/10.1016/j.cognition.2007.05.006.
-/

public section

namespace DomainsTest.Biology.Neuroscience.StructuralAmbiguitySurprisal

open scoped ENNReal
open WantedExt.Biology.WordSurprisalWanted
open WantedExt.Biology.StructuralAmbiguitySurprisalWanted

private noncomputable def law : PMF (Fin 4) :=
  PMF.ofFintype (fun _ => (1 : ℝ≥0∞) / 4) (by
    norm_num
    exact ENNReal.mul_inv_cancel (by norm_num) (by simp))

private def yieldWords (t : Fin 4) : List ℕ :=
  if t = 3 then [2] else if t = 1 then [0, 2] else [0, 1]

private def analyses (j : Bool) : Set (Fin 4) :=
  if j then {1, 2} else {0}

private theorem prefix_mass : structuralPrefixProbability law yieldWords [0] = 3 / 4 := by
  norm_num [structuralPrefixProbability, PMF.toOuterMeasure_apply_fintype,
    Fin.sum_univ_four, Set.indicator, law, yieldWords, List.IsPrefix]
  rw [← ENNReal.coe_ofNat 4, ← ENNReal.coe_inv (by norm_num : (4 : NNReal) ≠ 0),
    ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_ofNat 3,
    ← ENNReal.coe_div (by norm_num : (4 : NNReal) ≠ 0)]
  congr 1
  norm_num

private theorem continuation_mass :
    structuralPrefixProbability law yieldWords [0, 1] = 1 / 2 := by
  norm_num [structuralPrefixProbability, PMF.toOuterMeasure_apply_fintype,
    Fin.sum_univ_four, Set.indicator, law, yieldWords, List.IsPrefix]
  rw [← ENNReal.coe_ofNat 4, ← ENNReal.coe_inv (by norm_num : (4 : NNReal) ≠ 0),
    ← ENNReal.coe_add, ← ENNReal.coe_ofNat 2,
    ← ENNReal.coe_inv (by norm_num : (2 : NNReal) ≠ 0)]
  congr 1
  norm_num

private theorem impossible_mass : structuralPrefixProbability law yieldWords [0, 3] = 0 := by
  norm_num [structuralPrefixProbability, PMF.toOuterMeasure_apply_fintype,
    Fin.sum_univ_four, Set.indicator, law, yieldWords, List.IsPrefix]

private theorem disjoint_analyses : Pairwise fun j k => Disjoint (analyses j) (analyses k) := by
  intro j k hjk
  cases j <;> cases k <;> simp_all [analyses, Set.disjoint_left]

private theorem cover_analyses : ⋃ j, analyses j = {t | [0] <+: yieldWords t} := by
  ext t
  fin_cases t <;> simp [analyses, yieldWords, List.IsPrefix]

private theorem positive_analyses : ∀ j, 0 < law.toOuterMeasure (analyses j) := by
  intro j
  cases j <;> norm_num [analyses, law, PMF.toOuterMeasure_apply_fintype,
    Fin.sum_univ_four, Set.indicator]

private theorem next_probability :
    nextSymbolProbability (law.map yieldWords) [0] (some 1) = 2 / 3 := by
  have h := structuralAmbiguitySurprisal_spec law yieldWords [0]
    (by rw [prefix_mass]; norm_num) 2 (by norm_num) 1 analyses
    disjoint_analyses cover_analyses positive_analyses
  rw [h.2.2.1, show [0] ++ [1] = [0, 1] from rfl, prefix_mass, continuation_mass]
  rw [← ENNReal.coe_one, ← ENNReal.coe_ofNat 2, ← ENNReal.coe_ofNat 3,
    ← ENNReal.coe_ofNat 4,
    ← ENNReal.coe_div (by norm_num : (2 : NNReal) ≠ 0),
    ← ENNReal.coe_div (by norm_num : (4 : NNReal) ≠ 0),
    ← ENNReal.coe_div (by norm_num : (3 / 4 : NNReal) ≠ 0),
    ← ENNReal.coe_div (by norm_num : (3 : NNReal) ≠ 0)]
  congr 1
  norm_num

/-- `DomainsTest.Biology.Neuroscience.StructuralAmbiguitySurprisal.positive_case` checks
both prefix bridges, the conditional probability, the mixture, and both surprisal formulas
for a positive continuation, using logarithm base three. -/
theorem positive_case :
    ∃ (P : PMF (Fin 4)) (y : Fin 4 → List ℕ) (A : Bool → Set (Fin 4)),
    prefixProbability (P.map y) [0] = 3 / 4 ∧
    prefixProbability (P.map y) [0, 1] = 1 / 2 ∧
    nextSymbolProbability (P.map y) [0] (some 1) = 2 / 3 ∧
    wordSurprisal (P.map y) 3 [0] (some 1) =
      ENNReal.ofReal (Real.logb 3 (3 / 4 : ℝ≥0∞).toReal -
        Real.logb 3 (1 / 2 : ℝ≥0∞).toReal) ∧
    (∑' j, analysisWeight P y [0] A j *
      analysisContinuation P y [0] 1 A j) = 2 / 3 ∧
    wordSurprisal (P.map y) 3 [0] (some 1) =
      ENNReal.ofReal (-Real.logb 3 (2 / 3 : ℝ≥0∞).toReal) := by
  refine ⟨law, yieldWords, analyses, ?_⟩
  have h := structuralAmbiguitySurprisal_spec law yieldWords [0]
    (by rw [prefix_mass]; norm_num) 3 (by norm_num) 1 analyses
    disjoint_analyses cover_analyses positive_analyses
  have hm : (∑' j, analysisWeight law yieldWords [0] analyses j *
      analysisContinuation law yieldWords [0] 1 analyses j) = 2 / 3 :=
    h.2.2.2.2.1.symm.trans next_probability
  refine ⟨h.1.trans prefix_mass, h.2.1.trans continuation_mass,
    next_probability, ?_, hm, ?_⟩
  · simpa [prefix_mass, continuation_mass] using h.2.2.2.1
  · simpa only [hm, ite_eq_right (by simp : (2 / 3 : ℝ≥0∞) ≠ 0)]
      using h.2.2.2.2.2.1

private theorem analysis_predictions :
    analysisContinuation law yieldWords [0] 1 analyses false = 1 ∧
    analysisContinuation law yieldWords [0] 1 analyses true = 1 / 2 := by
  constructor
  · norm_num [analysisContinuation, analyses, law, PMF.toOuterMeasure_apply_fintype,
      Fin.sum_univ_four, Set.indicator, yieldWords, List.IsPrefix]
    exact ENNReal.div_self (by simp) (by simp)
  · norm_num [analysisContinuation, analyses, law, PMF.toOuterMeasure_apply_fintype,
      Fin.sum_univ_four, Set.indicator, yieldWords, List.IsPrefix]
    rw [← ENNReal.coe_ofNat 4, ← ENNReal.coe_inv (by norm_num : (4 : NNReal) ≠ 0),
      ← ENNReal.coe_add, ← ENNReal.coe_ofNat 2,
      ← ENNReal.coe_div (by norm_num : (4⁻¹ + 4⁻¹ : NNReal) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (2 : NNReal) ≠ 0)]
    congr 1
    norm_num

private theorem posterior_case :
    ∀ j, analysisWeight law yieldWords [0] analyses j *
      analysisContinuation law yieldWords [0] 1 analyses j /
        (∑' k, analysisWeight law yieldWords [0] analyses k *
          analysisContinuation law yieldWords [0] 1 analyses k) = 1 / 2 := by
  have h := structuralAmbiguitySurprisal_spec law yieldWords [0]
    (by rw [prefix_mass]; norm_num) 2 (by norm_num) 1 analyses
    disjoint_analyses cover_analyses positive_analyses
  have hn : nextSymbolProbability (law.map yieldWords) [0] (some 1) ≠ 0 := by
    rw [next_probability]
    simp
  intro j
  rw [← h.2.2.2.2.2.2 hn j, show [0] ++ [1] = [0, 1] from rfl, continuation_mass]
  cases j <;> norm_num [analyses, law, PMF.toOuterMeasure_apply_fintype,
    Fin.sum_univ_four, Set.indicator, yieldWords, List.IsPrefix]
  all_goals
    rw [← ENNReal.coe_ofNat 4, ← ENNReal.coe_inv (by norm_num : (4 : NNReal) ≠ 0),
      ← ENNReal.coe_ofNat 2, ← ENNReal.coe_inv (by norm_num : (2 : NNReal) ≠ 0),
      ← ENNReal.coe_div (by norm_num : (2⁻¹ : NNReal) ≠ 0)]
    congr 1
    norm_num

private theorem impossible_case :
    nextSymbolProbability (law.map yieldWords) [0] (some 3) = 0 ∧
    (∑' j, analysisWeight law yieldWords [0] analyses j *
      analysisContinuation law yieldWords [0] 3 analyses j) = 0 ∧
    wordSurprisal (law.map yieldWords) 2 [0] (some 3) = ∞ ∧
    wordSurprisal (law.map yieldWords) 2 [0] (some 3) =
      (if structuralPrefixProbability law yieldWords [0, 3] = 0 then ∞
       else ENNReal.ofReal (Real.logb 2 (3 / 4 : ℝ≥0∞).toReal -
        Real.logb 2 (structuralPrefixProbability law yieldWords [0, 3]).toReal)) := by
  have h := structuralAmbiguitySurprisal_spec law yieldWords [0]
    (by rw [prefix_mass]; norm_num) 2 (by norm_num) 3 analyses
    disjoint_analyses cover_analyses positive_analyses
  have hn : nextSymbolProbability (law.map yieldWords) [0] (some 3) = 0 := by
    simpa [impossible_mass] using h.2.2.1
  have hm : (∑' j, analysisWeight law yieldWords [0] analyses j *
      analysisContinuation law yieldWords [0] 3 analyses j) = 0 :=
    h.2.2.2.2.1.symm.trans hn
  have hs₂ : wordSurprisal (law.map yieldWords) 2 [0] (some 3) = ∞ := by
    simpa only [hm, ite_true] using h.2.2.2.2.2.1
  refine ⟨hn, hm, hs₂, ?_⟩
  simpa [prefix_mass] using h.2.2.2.1

end DomainsTest.Biology.Neuroscience.StructuralAmbiguitySurprisal
