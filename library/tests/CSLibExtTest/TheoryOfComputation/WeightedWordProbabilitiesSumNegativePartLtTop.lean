/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.WeightedWordProbabilitiesSumNegativePartLtTop
import Mathlib.Tactic.NormNum

/-! # Tests for the negative-part expectation of sum values -/

namespace WordProbabilityTest

open Cslib.Automata.WordProbability MeasureTheory
open scoped ENNReal

/-- One-word sets need not be measurable: here only the empty set and the whole space are. -/
example (A : WeightedNFA Bool Unit) (M : StoppingSource Bool Bool) :
    letI : MeasurableSpace (List Bool) := ⊥
    (∫⁻ w, (-(A.sumValue w)).toENNReal ∂M.wordLaw) < ⊤ :=
  letI : MeasurableSpace (List Bool) := ⊥
  sum_negativePart_lt_top A M

private instance : MeasurableSpace (List Bool) := ⊤
private instance : MeasurableSingletonClass (List Bool) := ⟨fun _ => trivial⟩

private def negativeLoop : WeightedNFA Bool Unit where
  start := Set.univ
  accept := Set.univ
  step _ a := if a then ∅ else Set.univ
  weight _ _ _ _ := -1

private theorem negative_singleton : 0 < (-(negativeLoop.sumValue [false])).toENNReal := by
  let run : negativeLoop.FiniteRun [false] :=
    ⟨(), (), Set.mem_univ _, Set.mem_univ _, .cons () () () false [] (by simp [negativeLoop])
      (.nil ())⟩
  have h : negativeLoop.sumValue [false] ≤ ((-1 : ℝ) : EReal) := by
    refine (iInf_le (fun r : negativeLoop.FiniteRun [false] =>
      ((negativeLoop.pathSum r.path : ℝ) : EReal)) run).trans ?_
    norm_num [run, negativeLoop]
  refine lt_of_lt_of_le ?_ (EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr h))
  simp [← EReal.coe_neg]

private theorem rejected_word : negativeLoop.sumValue [false, true] = ⊤ := by
  rw [negativeLoop.sumValue_eq_top_iff]
  simp [NFA.mem_accepts, NFA.evalFrom, NFA.stepSet, negativeLoop]

private noncomputable def delayedSource : StoppingSource Bool Bool where
  initial := some false
  row
    | false => PMF.pure (some (false, true))
    | true => PMF.ofFintype (fun _ => (Fintype.card (Option (Bool × Bool)) : ℝ≥0∞)⁻¹) (by
        simp [nsmul_eq_mul, ENNReal.mul_inv_cancel])
  reachesStop s := by
    cases s
    · refine ⟨true, Relation.ReflTransGen.single ⟨false, ?_⟩, ?_⟩ <;> simp [PMF.ofFintype_apply]
    · exact ⟨true, .refl, by simp [PMF.ofFintype_apply]⟩

/-- The source emits before it can stop. Accepted and rejected words both have positive mass. -/
example : 0 < delayedSource.wordLaw {[false, true]} ∧
    (-(negativeLoop.sumValue [false, true])).toENNReal = 0 ∧
    (∫⁻ w, (-(negativeLoop.sumValue w)).toENNReal ∂delayedSource.wordLaw) ∈
      Set.Ioo 0 ⊤ := by
  have hm : 0 < delayedSource.wordLaw {[false]} := by
    simp [StoppingSource.wordMass, delayedSource, pathMass]
  refine ⟨?_, by simp [rejected_word], ?_, sum_negativePart_lt_top negativeLoop delayedSource⟩
  · simp [StoppingSource.wordMass, delayedSource, pathMass]
  · rw [lintegral_countable']
    exact (ENNReal.mul_pos_iff.mpr ⟨negative_singleton, hm⟩).trans_le
      (le_tsum (fun w => (-(negativeLoop.sumValue w)).toENNReal * delayedSource.wordLaw {w})
        [false])

/-- The same automaton also has finite negative-part expectation when the source starts stopped. -/
example : (∫⁻ w, (-(negativeLoop.sumValue w)).toENNReal
    ∂{ delayedSource with initial := none }.wordLaw) < ⊤ :=
  sum_negativePart_lt_top negativeLoop { delayedSource with initial := none }

end WordProbabilityTest
