/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.CoordinatedWrightFisher.Algebra
import Domains.Biology.PopulationGenetics.Diffusion.CoordinatedWrightFisher.Laws
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Distinguishing tests for the ancestral and forward event conventions -/

open Domains.Biology.PopulationGenetics.CoordinatedWrightFisher
open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaCoalescent (mergerRate mergerRate_of_le)
open MeasureTheory Set
open scoped unitInterval NNReal ENNReal

private def unequal : Coeff := ⟨2, ![2, 5, 11]⟩
private def fourEntries : Coeff := ⟨3, ![2, 3, 7, 13]⟩
private noncomputable def reproductionHalf : I := ⟨1 / 2, by constructor <;> norm_num⟩

private theorem unequal_zero : entry unequal 0 = 2 := rfl
private theorem unequal_one : entry unequal 1 = 5 := rfl
private theorem unequal_two : entry unequal 2 = 11 := rfl

-- The middle Bernstein term includes the binomial multiplicity, not just x(1-x).
example : evaluate (1 / 4) unequal = 59 / 16 := by
  change ∑ i ∈ Finset.range 3, entry unequal i * basis 2 i (1 / 4) = _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [unequal_zero, unequal_one, unequal_two, basis]

-- A binary merger of three lines has a mixed middle coefficient, not a deletion.
example : entry (coalesce 2 fourEntries) 0 = 2 ∧
    entry (coalesce 2 fourEntries) 1 = 5 ∧ entry (coalesce 2 fourEntries) 2 = 13 := by
  refine ⟨?_, ?_, ?_⟩
  · change ((0 : ℕ) : ℝ) / (2 : ℕ) * 3 + (1 - (0 : ℕ) / (2 : ℕ)) * 2 = 2
    norm_num
  · change ((1 : ℕ) : ℝ) / (2 : ℕ) * 7 + (1 - (1 : ℕ) / (2 : ℕ)) * 3 = 5
    norm_num
  · change (2 : ℝ) / (2 : ℕ) * 13 + (1 - 2 / (2 : ℕ)) * 7 = 13
    norm_num

private noncomputable def rule (j : ℕ) : ℝ := if j = 0 then 0 else if j = 1 then 1 / 4 else 1

-- At the two nontrivial indices, the hypergeometric draw and the mixed-family rule both matter.
example : entry (branch 2 rule unequal) 1 = 7 / 2 ∧
    entry (branch 2 rule unequal) 2 = 6 := by
  constructor
  · change (∑ j ∈ Finset.range 3,
      hyperMass 3 1 2 j *
        (rule j * entry unequal (2 - j) + (1 - rule j) * entry unequal (1 - j))) = _
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [hyperMass, rule, unequal_zero, unequal_one, unequal_two]
  · change (∑ j ∈ Finset.range 3,
      hyperMass 3 2 2 j *
        (rule j * entry unequal (3 - j) + (1 - rule j) * entry unequal (2 - j))) = _
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [hyperMass, rule, unequal_zero, unequal_one, unequal_two]

-- Forced type a shifts the old index; forced type A reads the same index.
example : entry (mutate true 1 unequal) 1 = 11 ∧ entry (mutate false 1 unequal) 1 = 5 := by
  exact ⟨rfl, rfl⟩

-- Non-symmetric pair fixtures would fail if either the sign or the parent rule were swapped.
example : evaluate (1 / 4) (coordinated true 1 (linear 2 6)) = 15 / 4 ∧
    evaluate (1 / 4) (coordinated false 1 (linear 2 6)) = 9 / 4 := by
  rw [linear_pair_duality, linear_pair_duality]
  norm_num [evaluate_linear, environmentUpdate]

-- Neutral change has a squared mark before division, and exactly one x(1-x) afterwards.
example : neutralChange (fun x => x ^ 2) (1 / 4) (1 / 2) = 3 / 64 ∧
    neutralChange (fun x => x ^ 2) (1 / 4) (1 / 2) / (1 / 2) ^ 2 = 3 / 16 := by
  norm_num [neutralChange_square]

-- Positive mutation marks and positive environment marks are different maps.
example : mutationUpdate (1 / 4) (1 / 2) = 5 / 8 ∧
    mutationUpdate (1 / 4) (-1 / 2) = 1 / 8 ∧
    environmentUpdate (1 / 4) (1 / 2) = 11 / 32 := by
  norm_num [mutationUpdate, environmentUpdate]

-- Signed rates use the (k-1) exponent, the correct side, and no contribution at +1.
example : signedRate (Measure.dirac (1 / 4 : ℝ)) true 3 2 = 3 / 16 ∧
    signedRate (Measure.dirac (-1 / 2 : ℝ)) true 3 2 = 0 ∧
    signedRate (Measure.dirac (-1 / 2 : ℝ)) false 3 2 = 1 / 4 ∧
    signedRate (Measure.dirac (1 : ℝ)) true 2 2 = 0 := by
  classical
  norm_num [signedRate, setIntegral_dirac, mem_Ioo]

-- A point mass at one gives the full merger, not binary Kingman mergers of three lines.
example : mergerRate (Measure.dirac (1 : I)) 3 2 = 0 ∧
    mergerRate (Measure.dirac (1 : I)) 3 3 = 1 := by
  rw [mergerRate_of_le _ (by decide) (by decide), mergerRate_of_le _ (by decide) (by decide)]
  norm_num

-- Interior logarithmic rate is finite and nonzero; both endpoint rates are infinite.
example : coalescenceCost (Measure.dirac (0 : I)) = ⊤ ∧
    coalescenceCost (Measure.dirac (1 : I)) = ⊤ ∧
    coalescenceCost (Measure.dirac reproductionHalf) = ENNReal.ofReal (4 * Real.log 2) := by
  have h0 : reproductionHalf ≠ 0 := by
    intro h
    have he := congrArg Subtype.val h
    norm_num [reproductionHalf] at he
  have h1 : reproductionHalf ≠ 1 := by
    intro h
    have he := congrArg Subtype.val h
    norm_num [reproductionHalf] at he
  refine ⟨by simp [coalescenceCost_dirac, logDensity],
    by simp [coalescenceCost_dirac, logDensity], ?_⟩
  rw [coalescenceCost_dirac, logDensity, ite_eq_right (not_or.mpr ⟨h0, h1⟩)]
  change ENNReal.ofReal (-Real.log (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2) = _
  congr 1
  have hl : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, hl]
  ring

private def individualOnly : Model where
  reproduction := 0
  environment := 0
  mutation := 0
  finite_reproduction := inferInstance
  finite_environment := inferInstance
  finite_mutation := inferInstance
  environment_zero := rfl
  mutation_zero := rfl
  kappa := 2
  kappa_gt := by decide
  beta := fun _ => 0
  color := fun _ i => if i = 0 then 0 else 1
  color_zero := by simp
  color_full := by
    intro l hl _
    have hn : l ≠ 0 := by omega
    simp [hn]
  theta := fun b => if b then 2 else 3

-- With just individual mutations, the drift and the degree-one dual pairing are nonzero.
example : forwardGenerator individualOnly id (1 / 4) = 3 / 4 ∧
    dualGenerator individualOnly (evaluate (1 / 4)) (linear 0 1) = 3 / 4 := by
  have hE : events individualOnly 1 =
      {Event.select 2, Event.force true 1, Event.force false 1,
        Event.pair true 1, Event.pair false 1} := by decide
  constructor
  · norm_num [forwardGenerator, selectionDrift, individualOnly]
  · rw [dualGenerator, show (linear 0 1).1 = 1 by rfl, hE]
    norm_num [eventRate, applyEvent, signedRate, individualOnly, evaluate_linear,
      linear_force_duality, Finset.sum_insert]

-- With two lines, the individual mutation rates are doubled. Using θ alone would give 3/16.
example : eventRate individualOnly 2 (Event.force true 1) = 4 ∧
    eventRate individualOnly 2 (Event.force false 1) = 6 ∧
    forwardGenerator individualOnly (fun x => x ^ 2) (1 / 4) = 3 / 8 ∧
    dualGenerator individualOnly (evaluate (1 / 4)) (momentVector 2) = 3 / 8 := by
  have hE : events individualOnly 2 =
      {Event.coal 2, Event.select 2,
        Event.force true 1, Event.force true 2, Event.force false 1, Event.force false 2,
        Event.pair true 1, Event.pair true 2, Event.pair false 1, Event.pair false 2} := by decide
  have hm (b : Bool) : evaluate (1 / 4) (mutate b 1 (momentVector 2)) =
      if b then 1 / 4 else 0 := by
    have hd : (mutate b 1 (momentVector 2)).1 = 1 := rfl
    have h0 : entry (mutate b 1 (momentVector 2)) 0 = 0 := by cases b <;> rfl
    have h1 : entry (mutate b 1 (momentVector 2)) 1 = if b then 1 else 0 := by
      cases b <;> rfl
    simp only [evaluate, hd, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1]
    cases b <;> norm_num [basis]
  have hderiv : deriv (fun x : ℝ => x ^ 2) (1 / 4) = 1 / 2 := by
    norm_num [deriv_pow_field]
  refine ⟨by norm_num [eventRate, signedRate, individualOnly],
    by norm_num [eventRate, signedRate, individualOnly], ?_, ?_⟩
  · norm_num [forwardGenerator, selectionDrift, individualOnly, hderiv]
  · rw [dualGenerator, show (momentVector 2).1 = 2 by rfl, hE]
    norm_num [eventRate, applyEvent, signedRate, individualOnly, evaluate_momentVector,
      hm, mergerRate_of_le, Finset.sum_insert]

-- The stationary recursion sees the squared-parent rule, not a single copied lineage.
example : eventMoment individualOnly (fun n => (1 / 4 : ℝ) ^ n) 2 (Event.pair true 1) = 7 / 64 ∧
    eventMoment individualOnly (fun n => (1 / 4 : ℝ) ^ n) 2 (Event.pair false 1) = 1 / 64 ∧
    eventMoment individualOnly (fun n => (1 / 4 : ℝ) ^ n) 2 (Event.force true 1) = 1 / 4 ∧
    eventMoment individualOnly (fun n => (1 / 4 : ℝ) ^ n) 2 (Event.force false 1) = 0 := by
  norm_num [eventMoment, Finset.sum_range_succ]

-- Positive individual mutation can meet the criterion even if the neutral cost is zero.
example : RecurrenceCriterion individualOnly ∧ BidirectionalMutation individualOnly := by
  constructor
  · norm_num [RecurrenceCriterion, burden, coalescenceCost, individualOnly]
  · intro b
    cases b <;> norm_num [individualOnly]

-- The line-zero state is absorbing before any application of a positive family rate.
example (P : Model) : dualGenerator P (evaluate (3 / 4)) (scalar 5) = 0 :=
  dualGenerator_scalar P _ _
