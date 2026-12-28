/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.EpistasisModifiedOutcome
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.FinCases

/-!
# Tests for modified outcomes and outcome-weighted learning

A unit with `A = 1` has modified outcome `Y / e(X)`, and a unit with `A = -1` has
`-Y / (1 - e(X))`. A phenotype that vanishes gives the objective `0` for every score function.

The minimizer hypothesis of `modifiedOutcome_and_outcomeWeightedLearning` can hold: on the
two-point space `Fin 2` with the uniform law, a singleton genotype space (`Unit`), `A = 1` at `0`
and `A = -1` at `1`, and the phenotype `1`, both conditional means are `1`. The zero score function
then minimizes the objective, and every minimizer vanishes at the observed genotype, the only point
of `Unit`, as the log ratio `log (1 / 1) = 0` says.
-/

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Causality
open Domains.Biology.StatisticalGenetics.EpistasisModifiedOutcome

namespace DomainsTest.Biology.StatisticalGenetics.EpistasisModifiedOutcome

section Values

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : Ω → ℝ) (X : Ω → 𝒳)
  (Y : Ω → ℝ)

example (ω : Ω) (h : A ω = 1) :
    modifiedOutcome P A X Y ω = Y ω / propensity P (A ⁻¹' {1}) X (X ω) := by
  simp only [modifiedOutcome, h]
  ring

example (ω : Ω) (h : A ω = -1) :
    modifiedOutcome P A X Y ω = -(Y ω / (1 - propensity P (A ⁻¹' {1}) X (X ω))) := by
  simp only [modifiedOutcome, h]
  ring

example (d : 𝒳 → ℝ) : outcomeWeightedRisk P A X (fun _ => 0) d = 0 := by
  simp [outcomeWeightedRisk]

end Values

section TwoPoints

/-- The uniform law on the two points of `Fin 2`. -/
private noncomputable abbrev P₂ : Measure (Fin 2) := uniformOn Set.univ

/-- The target SNP: `1` at `0` and `-1` at `1`. -/
private noncomputable def A₂ (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- The genotype, with values in the singleton genotype space `Unit`. -/
private def X₂ (_ : Fin 2) : Unit := ()

/-- A constant phenotype. -/
private def Y₂ (_ : Fin 2) : ℝ := 1

private theorem A₂_values (i : Fin 2) : A₂ i = 1 ∨ A₂ i = -1 := by
  fin_cases i <;> simp [A₂]

/-- Both conditional means are `1`. -/
private theorem condMean_eq_one (a : ℝ) (ha : a = 1 ∨ a = -1) (x : Unit) :
    ∫ i, Y₂ i ∂P₂[|A₂ ⁻¹' {a} ∩ X₂ ⁻¹' {x}] = 1 := by
  have hne : (A₂ ⁻¹' {a} ∩ X₂ ⁻¹' {x}).Nonempty := by
    rcases ha with rfl | rfl
    · exact ⟨0, by simp [A₂, X₂]⟩
    · exact ⟨1, by simp [A₂, X₂]⟩
  have h0 : P₂ (A₂ ⁻¹' {a} ∩ X₂ ⁻¹' {x}) ≠ 0 := by
    rw [Ne, uniformOn_eq_zero_iff Set.finite_univ, Set.univ_inter]
    exact hne.ne_empty
  have := cond_isProbabilityMeasure h0
  simp [Y₂]

example : ∃ d : Unit → ℝ, ∀ d' : Unit → ℝ,
    outcomeWeightedRisk P₂ A₂ X₂ Y₂ d ≤ outcomeWeightedRisk P₂ A₂ X₂ Y₂ d' :=
  ⟨_, outcomeWeightedRisk_log_div_le (Y := Y₂) Measurable.of_discrete A₂_values
    Measurable.of_discrete (integrable_const 1) fun x _ => by
      rw [condMean_eq_one 1 (Or.inl rfl), condMean_eq_one (-1) (Or.inr rfl)]
      exact ⟨one_pos, one_pos⟩⟩

example (d : Unit → ℝ)
    (hd : ∀ d' : Unit → ℝ,
      outcomeWeightedRisk P₂ A₂ X₂ Y₂ d ≤ outcomeWeightedRisk P₂ A₂ X₂ Y₂ d') :
    d () = 0 := by
  have h := ((modifiedOutcome_and_outcomeWeightedLearning (P := P₂) (Y := Y₂)
    Measurable.of_discrete A₂_values Measurable.of_discrete (integrable_const 1)).2.2.2 d hd ()
    (by rw [condMean_eq_one 1 (Or.inl rfl)]; exact one_pos)
    (by rw [condMean_eq_one (-1) (Or.inr rfl)]; exact one_pos)).1
  rw [h, condMean_eq_one 1 (Or.inl rfl), condMean_eq_one (-1) (Or.inr rfl)]
  simp

end TwoPoints

end DomainsTest.Biology.StatisticalGenetics.EpistasisModifiedOutcome
