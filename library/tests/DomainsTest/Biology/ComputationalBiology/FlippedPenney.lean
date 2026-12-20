/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.FlippedPenney
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic

open MeasureTheory Domains.Biology.ComputationalBiology.StringCorrelation
open Domains.Biology.ComputationalBiology.FlippedPenney

namespace DomainsTest.Biology.ComputationalBiology.FlippedPenney

private noncomputable def coin : Measure Bool := Measure.uniformOfFinset Finset.univ
private instance : IsProbabilityMeasure coin := ⟨by
  simp [coin, Measure.uniformOfFinset_apply, ENNReal.div_self (by norm_num : (2 : ENNReal) ≠ 0)
    (by norm_num : (2 : ENNReal) ≠ ⊤)]⟩
private theorem fair : IsUniformLetterLaw coin := fun _ =>
  Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _)

private abbrev A := List.replicate 6 false
private abbrev B := [false, true, true, false, true, true]

-- A nonexceptional response: verify the direction and value on the actual product measure.
example : win coin A B = 31 / 49 ∧ win coin B A = 18 / 49 := by
  have e := conway_odds coin fair A B (by decide) (by decide) (by decide) (by decide)
  have evals : corr A A 2 = 63 ∧ corr A B 2 = 1 ∧ corr B B 2 = 36 ∧ corr B A 2 = 0 := by
    have aa : corrSet A A = {1, 2, 3, 4, 5, 6} := by decide
    have ab : corrSet A B = {1} := by decide
    have bb : corrSet B B = {3, 6} := by decide
    have ba : corrSet B A = ∅ := by decide
    norm_num [corr, aa, ab, bb, ba, Finset.sum_insert]
  change win coin A B * _ = win coin B A * _ at e
  rw [evals.1, evals.2.1, evals.2.2.1, evals.2.2.2] at e
  norm_num at e
  have norm := win_add_swap coin fair (A := A) (B := B) (by decide) (by decide) (by decide)
  constructor <;> linarith

-- The best-reply ties are real probabilities, not merely equal leading numbers.
example : win coin A (List.replicate 5 false ++ [true]) = 1 / 2 ∧
    win coin A (List.replicate 6 true) = 1 / 2 := by
  constructor
  · exact (constant_replies coin fair (n := 6) (by decide) false (by decide) (by decide)).2.mpr
      (Or.inr rfl)
  · exact (constant_replies coin fair (n := 6) (by decide) false (by decide) (by decide)).2.mpr
      (Or.inl rfl)

-- Equalizing against one constant opener does not make that response an optimal opener.
example : security coin (List.replicate 5 false ++ [true]) < 1 / 2 := by
  obtain ⟨hub, he⟩ := optimal_first_words coin fair (n := 6) (by decide)
    (A := List.replicate 5 false ++ [true]) (by decide)
  exact lt_of_le_of_ne hub (mt he.mp (by decide))

#print axioms Domains.Biology.ComputationalBiology.FlippedPenney.optimal_first_words

end DomainsTest.Biology.ComputationalBiology.FlippedPenney
