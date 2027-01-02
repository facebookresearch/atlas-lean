/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.WeightedWordProbabilitiesSumExpectationEqTopIff
import Mathlib.Tactic.NormNum

/-! # Positive and zero mass on rejected words -/

namespace Cslib.Automata.WordProbability

open ProbabilityTheory
open scoped ENNReal

private instance : MeasurableSpace (List Bool) := ⊤
private instance : MeasurableSingletonClass (List Bool) := ⟨fun _ => trivial⟩

private def falseLoop : WeightedNFA Bool Unit where
  start := Set.univ
  accept := Set.univ
  step _ a := if a then ∅ else Set.univ
  weight _ _ _ _ := -2

private theorem accepts_of_no_true (w : List Bool) (h : true ∉ w) :
    w ∈ falseLoop.toNFA.accepts := by
  induction w with
  | nil => simp [NFA.mem_accepts, falseLoop]
  | cons a w ih =>
    cases a with
    | false =>
      simpa [NFA.mem_accepts, NFA.evalFrom_cons, NFA.stepSet, falseLoop] using
        ih (fun hw => h (List.mem_cons_of_mem _ hw))
    | true => exact (h (by simp)).elim

private theorem rejects_true : [true] ∉ falseLoop.toNFA.accepts := by
  simp [NFA.mem_accepts, NFA.evalFrom, NFA.stepSet, falseLoop]

private noncomputable def repeatFalseRow : PMF (Option (Bool × Bool)) :=
  PMF.ofFintype (fun e => if e = none ∨ e = some (false, true) then (2 : ℝ≥0∞)⁻¹ else 0) (by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp [← two_mul, ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)])

private noncomputable def onlyFalse : StoppingSource Bool Bool where
  initial := some false
  row
    | false => PMF.pure (some (false, true))
    | true => repeatFalseRow
  reachesStop
    | false => ⟨true, .single ⟨false, by simp⟩, by simp [repeatFalseRow, PMF.ofFintype_apply]⟩
    | true => ⟨true, .refl, by simp [repeatFalseRow, PMF.ofFintype_apply]⟩

private theorem onlyFalse_support (w : List Bool) (s : Bool)
    (h : 0 < pathMass (fun i a j => onlyFalse.row i (some (a, j)))
      (fun i => onlyFalse.row i none) w s) : true ∉ w := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih =>
    cases a <;> cases s <;>
      simp_all [pathMass, onlyFalse, repeatFalseRow,
        PMF.ofFintype_apply, PMF.pure_apply, pos_iff_ne_zero, mul_eq_zero]

example : 0 < onlyFalse.wordMass [false, false] ∧ onlyFalse.wordMass [true] = 0 := by
  simp [StoppingSource.wordMass, onlyFalse, pathMass, repeatFalseRow,
    PMF.ofFintype_apply, PMF.pure_apply, pos_iff_ne_zero, mul_eq_zero]

/-- The uniform source charges a rejected word even though every nonempty
accepted word has negative sum. -/
example : signedMean (StoppingSource.uniform Bool).wordLaw falseLoop.sumValue = ⊤ := by
  apply (sum_expectation_eq_top_iff _ _).mpr
  refine ⟨[true], ?_, rejects_true⟩
  rw [StoppingSource.uniform_wordMass]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp)))

/-- The live source can emit arbitrarily many letters before stopping and only charges accepted
words. In particular, the infinite value on `[true]` has no effect on this expectation. -/
example : signedMean onlyFalse.wordLaw falseLoop.sumValue ≠ ⊤ := by
  intro h
  obtain ⟨w, hm, hr⟩ := (sum_expectation_eq_top_iff _ _).mp h
  exact hr (accepts_of_no_true w (onlyFalse_support w false hm))

end Cslib.Automata.WordProbability
