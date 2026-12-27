/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.GroupedMixtureIdentification
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic

/-! # Two groups that agree on pairs but differ on triples -/

noncomputable section
open MeasureTheory ProbabilityTheory ProbabilityTheory.GroupedMixture Finset
open scoped NNReal ENNReal
namespace MathlibExtTest.Probability.GroupedMixtureIdentification

private abbrev coin (p : unitInterval) : ProbabilityMeasure Bool :=
  ⟨bernoulliMeasure true false p, inferInstance⟩
private abbrev third : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
private abbrev twoThirds : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩
private abbrev mixture (a b : ℝ≥0) (s t : unitInterval) :=
  Finsupp.single (coin s) a + Finsupp.single (coin t) b
private abbrev evenMix := mixture (1 / 4) (3 / 4) 0 twoThirds
private abbrev oddMix := mixture (3 / 4) (1 / 4) third 1

private lemma as_sum (n) (a b : ℝ≥0) (s t : unitInterval) :
    groupLaw n (mixture a b s t) = a • Measure.pi (fun _ : Fin n ↦ (coin s : Measure Bool)) +
      b • Measure.pi (fun _ : Fin n ↦ (coin t : Measure Bool)) := by
  rw [groupLaw, mixture, Finsupp.sum_add_index' (by simp) (by simp [add_smul])]
  simp

private lemma mass (a b : ℝ≥0) (s t : unitInterval) {n : ℕ} (x : Fin n → Bool) :
    (groupLaw n (mixture a b s t)).real {x} =
      a * (∏ i, if x i then (s : ℝ) else 1 - s) + b * (∏ i, if x i then (t : ℝ) else 1 - t) := by
  rw [as_sum, measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply]
  have h (u : unitInterval) : (Measure.pi (fun _ : Fin n ↦ (coin u : Measure Bool))).real {x} =
      ∏ i, if x i then (u : ℝ) else 1 - u := by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]; apply prod_congr rfl; intro i _
    change (bernoulliMeasure true false u).real {x i} = _; cases x i <;> simp
  rw [h, h]

-- This compares all four ordered outcomes, not merely the chance of two successes.
example : groupLaw 2 evenMix = groupLaw 2 oddMix := by
  apply Measure.ext_of_singleton; intro x
  apply (measureReal_eq_measureReal_iff (by rw [as_sum]; finiteness) (by rw [as_sum]; finiteness)).1
  rw [mass, mass, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  cases x 0 <;> cases x 1 <;> norm_num [third, twoThirds]

-- Three successes reveal the difference: 2/9 against 5/18.
example : (groupLaw 3 evenMix).real {fun _ ↦ true} = 2 / 9 ∧
    (groupLaw 3 oddMix).real {fun _ ↦ true} = 5 / 18 := by
  constructor <;> rw [mass] <;> norm_num [Fin.prod_univ_three, third, twoThirds]

-- Four observations also exclude a competitor of unspecified and possibly much larger order.
example (q : ProbabilityMeasure Bool →₀ ℝ≥0) (he : groupLaw 4 evenMix = groupLaw 4 q) :
    evenMix = q := by
  apply (groupLaw_eq_iff_of_twice_card evenMix q ?_).1 he
  classical
  have h := Finsupp.support_add (g₁ := Finsupp.single (coin 0) (1 / 4 : ℝ≥0))
    (g₂ := Finsupp.single (coin twoThirds) (3 / 4 : ℝ≥0))
  have h' := (card_le_card h).trans (card_union_le ..)
  change 2 * evenMix.support.card ≤ 4
  have e : evenMix.support.card ≤ 2 := by
    simpa [evenMix, mixture, Finsupp.support_single, show (1 / 4 : ℝ≥0) ≠ 0 by norm_num,
      show (3 / 4 : ℝ≥0) ≠ 0 by norm_num] using h'
  omega

-- At the unrestricted threshold the competitor really can have MORE components:
-- two coins and three coins agree on triples; four observations separate them.
example : ∃ p q : ProbabilityMeasure Bool →₀ ℝ≥0, p.support.card = 2 ∧ q.support.card = 3 ∧
    groupLaw 3 p = groupLaw 3 q ∧ groupLaw 4 p ≠ groupLaw 4 q := by
  obtain ⟨p, q, hp, hq, _, _, _, hagree⟩ := exists_disjoint_bernoulli_mixtures 4 (by decide)
  refine ⟨p, q, hp, hq, hagree 3 (by decide), fun he ↦ ?_⟩
  have equal := (groupLaw_eq_iff_of_twice_card p q (by omega)).1 he
  rw [equal] at hp; omega

end MathlibExtTest.Probability.GroupedMixtureIdentification
