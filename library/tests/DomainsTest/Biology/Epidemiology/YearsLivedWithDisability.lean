/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.YearsLivedWithDisability
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Regressions for severity-weighted years lived with disability -/

set_option autoImplicit false

namespace Domains.Biology.Epidemiology.YearsLivedWithDisability.Tests

open Finset MeasureTheory ProbabilityTheory MathlibExt.Biology.Demography.LifeTable

/-! ### Unadjusted years lived with disability

The four severity levels of osteoarthritis (asymptomatic, mild, moderate and severe) have the
disability weights `0`, `0.023`, `0.079` and `0.165` of the source's appendix. With `100`, `50`,
`30` and `20` people at these levels, the cause's YLDs are
`50 * 0.023 + 30 * 0.079 + 20 * 0.165 = 6.82`, and in a stratum of `10000` people the rate is
`68.2` per `100000`. -/

private def oaWeight : Fin 4 → ℝ := ![0, 0.023, 0.079, 0.165]

private def oaPrevalence : Fin 4 → ℝ := ![100, 50, 30, 20]

example : yld oaPrevalence oaWeight = 6.82 := by
  simp [yld, oaPrevalence, oaWeight, Fin.sum_univ_four]
  norm_num

example : 100000 * yld oaPrevalence oaWeight / 10000 = 68.2 := by
  simp [yld, oaPrevalence, oaWeight, Fin.sum_univ_four]
  norm_num

-- The asymptomatic people contribute nothing: only the weighted levels count.
example : yld ![100, 0, 0, 0] oaWeight = 0 := by
  simp [yld, oaWeight, Fin.sum_univ_four]

example : yld oaPrevalence oaWeight ≤ ∑ s, oaPrevalence s :=
  yld_le_sum (fun s => by fin_cases s <;> norm_num [oaPrevalence])
    (fun s => by fin_cases s <;> norm_num [oaWeight])

/-! ### Age standardization

Two age groups of sizes `1000` and `2000` have `100` and `400` prevalent cases of a cause with one
severity level of weight `1 / 2`, so YLD rates `5000` and `10000` per `100000`. Under a reference
population with sizes `3` and `1`, the age-standardized rate is `(3 * 5000 + 10000) / 4 = 6250`. -/

private def agePrevalence : Fin 2 → Fin 1 → ℝ := ![![100], ![400]]

example :
    directlyStandardizedRate ![3, 1] (fun a => 100000 * yld (agePrevalence a) ![1 / 2] /
      ![1000, 2000] a) = 6250 := by
  rw [directlyStandardizedRate_yld]
  simp [yld, agePrevalence, Fin.sum_univ_two]
  norm_num

-- The standardized rate does not depend on the scale of the reference population.
example :
    directlyStandardizedRate ![3, 1] (fun a => 100000 * yld (agePrevalence a) ![1 / 2] /
      ![1000, 2000] a) =
    directlyStandardizedRate ![3 / 4, 1 / 4] (fun a => 100000 * yld (agePrevalence a) ![1 / 2] /
      ![1000, 2000] a) := by
  rw [directlyStandardizedRate_yld, directlyStandardizedRate_yld]
  simp [yld, agePrevalence, Fin.sum_univ_two]
  norm_num

/-! ### Combined disability

Two states of weight `1 / 2` combine to `1 - (1 / 2) * (1 / 2) = 3 / 4`, strictly below
`min 1 (1 / 2 + 1 / 2) = 1`. -/

private theorem half_half_mem (i : Fin 2) : ![(1 : ℝ) / 2, 1 / 2] i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> norm_num

private theorem card_pos_half_half : #{i | 0 < ![(1 : ℝ) / 2, 1 / 2] i} = 2 := by
  rw [filter_true_of_mem fun i _ => by fin_cases i <;> norm_num]
  rfl

example : combinedDisability ![(1 : ℝ) / 2, 1 / 2] univ = 3 / 4 := by
  simp [combinedDisability, Fin.prod_univ_two]
  norm_num

example : combinedDisability ![(1 : ℝ) / 2, 1 / 2] univ < min 1 (∑ i, ![(1 : ℝ) / 2, 1 / 2] i) :=
  (combinedDisability_bounds fun i _ => half_half_mem i).2.2.2.2.1
    (fun i _ => by fin_cases i <;> norm_num) (by rw [card_pos_half_half]; norm_num)

-- The weights `1`, `1 / 2` and `1 / 2`: one weight is `1`, so the bound is an equality,
-- `combinedDisability = 1 = min 1 2`, although two weights are positive.
private theorem one_half_half_mem (i : Fin 3) :
    ![(1 : ℝ), 1 / 2, 1 / 2] i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> norm_num

example : combinedDisability ![(1 : ℝ), 1 / 2, 1 / 2] univ =
    min 1 (∑ i, ![(1 : ℝ), 1 / 2, 1 / 2] i) :=
  (combinedDisability_bounds fun i _ => one_half_half_mem i).2.2.2.2.2.2
    (Or.inl ⟨0, mem_univ _, by simp⟩)

example : combinedDisability ![(1 : ℝ), 1 / 2, 1 / 2] univ = 1 := by
  simp [combinedDisability, Fin.prod_univ_three]

example : min 1 (∑ i, ![(1 : ℝ), 1 / 2, 1 / 2] i) = 1 := by
  simp [Fin.sum_univ_three]
  norm_num

-- At most one positive weight: the combined disability is the sum of the weights.
private theorem card_pos_zero_tenths : #{i | 0 < ![(0 : ℝ), 3 / 10] i} = 1 := by
  rw [show ({i | 0 < ![(0 : ℝ), 3 / 10] i} : Finset (Fin 2)) = {1} by
    ext i
    fin_cases i <;> norm_num]
  rfl

example : combinedDisability ![(0 : ℝ), 3 / 10] univ = ∑ i, ![(0 : ℝ), 3 / 10] i :=
  ((combinedDisability_bounds fun i _ => by fin_cases i <;> norm_num).2.2.2.1).2
    card_pos_zero_tenths.le

example : combinedDisability ![(0 : ℝ), 3 / 10] univ = 3 / 10 := by
  simp [combinedDisability, Fin.prod_univ_two]

-- Two positive weights below `1`: the combined disability is strictly below their sum.
example : combinedDisability ![(1 : ℝ) / 2, 1 / 2] univ ≠ ∑ i, ![(1 : ℝ) / 2, 1 / 2] i := by
  rw [ne_eq, (combinedDisability_bounds fun i _ => half_half_mem i).2.2.2.1, card_pos_half_half]
  norm_num

-- The empty set of states has combined disability `0`.
example : combinedDisability ![(1 : ℝ) / 2, 1 / 2] ∅ = 0 :=
  combinedDisability_empty _

-- Adding a state never lowers the combined disability.
example : combinedDisability ![(1 : ℝ) / 2, 1 / 2] {0} ≤
    combinedDisability ![(1 : ℝ) / 2, 1 / 2] univ :=
  combinedDisability_mono (fun i _ => half_half_mem i) (subset_univ _)

/-! ### Apportionment

The combined disability `3 / 4` of two states of weight `1 / 2` is split equally, `3 / 8` each,
below each weight. For the weights `1`, `1 / 2` and `1 / 2`, the combined disability `1` is split
in proportion `1 / 2`, `1 / 4` and `1 / 4`. -/

example (i : Fin 2) : apportionedDisability ![(1 : ℝ) / 2, 1 / 2] univ i = 3 / 8 := by
  fin_cases i <;>
    simp [apportionedDisability, combinedDisability, Fin.prod_univ_two, Fin.sum_univ_two] <;>
    norm_num

example : ∑ i, apportionedDisability ![(1 : ℝ) / 2, 1 / 2] univ i = 3 / 4 := by
  rw [(apportionedDisability_bounds fun i _ => half_half_mem i).2.1]
  simp [combinedDisability, Fin.prod_univ_two]
  norm_num

example (i : Fin 2) : apportionedDisability ![(1 : ℝ) / 2, 1 / 2] univ i ≤ 1 / 2 := by
  have := ((apportionedDisability_bounds fun i _ => half_half_mem i).1 i (mem_univ i)).2
  fin_cases i <;> simpa using this

example : apportionedDisability ![(1 : ℝ), 1 / 2, 1 / 2] univ 1 = 1 / 4 := by
  simp [apportionedDisability, combinedDisability, Fin.prod_univ_three, Fin.sum_univ_three]
  norm_num

-- A state whose weight is the only positive one keeps it whole.
example : apportionedDisability ![(0 : ℝ), 3 / 10] univ 1 = 3 / 10 := by
  simp [apportionedDisability, combinedDisability, Fin.prod_univ_two, Fin.sum_univ_two]

-- All weights `0`: every share is `0`, by the convention `x / 0 = 0`.
example (i : Fin 2) : apportionedDisability ![(0 : ℝ), 0] univ i = 0 :=
  ((apportionedDisability_bounds fun i _ => by fin_cases i <;> norm_num).2.2
    (fun i _ => by fin_cases i <;> rfl)).2 i (mem_univ i)

/-! ### An independent model

Two causes with one severity level each, of disability weight `1 / 2`, in a stratum of `1000`
people of whom `500` have each cause. An individual has each cause independently with probability
`1 / 2`: the product of two Bernoulli laws on `Fin 2 → Bool`. Both causes occur together with
probability `1 / 4`. The expected combined disability is `1 - (1 - 1 / 4) ^ 2 = 7 / 16`, so the
comorbidity-adjusted YLDs of the two causes sum to `1000 * 7 / 16 = 437.5`, below the
`250 + 250 = 500` unadjusted YLDs. -/

private abbrev State := Σ _ : Fin 2, Fin 1

private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def law : Measure (Fin 2 → Bool) :=
  Measure.pi fun _ => bernoulliMeasure true false half

private instance : IsProbabilityMeasure law := by
  unfold law
  infer_instance

/-- The causes an individual has. -/
private def present (ω : Fin 2 → Bool) : Finset State := {i | ω i.1 = true}

private noncomputable def weight : (k : Fin 2) → Fin 1 → ℝ := fun _ _ => 1 / 2

private def prevalence : (k : Fin 2) → Fin 1 → ℝ := fun _ _ => 500

private theorem measurable_present : Measurable present :=
  Measurable.of_discrete

private theorem prob_present (k : Fin 2) (s : Fin 1) :
    law.real {ω | (⟨k, s⟩ : State) ∈ present ω} = prevalence k s / 1000 := by
  have hset : {ω | (⟨k, s⟩ : State) ∈ present ω} =
      (Function.eval k : (Fin 2 → Bool) → Bool) ⁻¹' {true} := by
    ext ω
    simp [present]
  rw [hset, law, (measurePreserving_eval _ k).measureReal_preimage
    (measurableSet_singleton _).nullMeasurableSet]
  rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp)]
  simp [half, prevalence]
  norm_num

private theorem iIndepFun_present :
    iIndepFun (fun k ω => {i ∈ present ω | i.1 = k}) law := by
  have h := iIndepFun_pi (μ := fun _ : Fin 2 => bernoulliMeasure true false half)
    (X := fun k (b : Bool) => if b then ({⟨k, 0⟩} : Finset State) else ∅)
    (fun _ => Measurable.of_discrete.aemeasurable)
  have heq : (fun k ω => {i ∈ present ω | i.1 = k}) = fun (k : Fin 2) (ω : Fin 2 → Bool) =>
      if ω k = true then ({⟨k, 0⟩} : Finset State) else ∅ := by
    funext k ω
    ext ⟨k', s⟩
    fin_cases s
    by_cases hk : k' = k
    · subst hk
      cases h' : ω k' <;> simp [present, h']
    · split_ifs <;> simp [present, hk]
  rw [heq]
  exact h

private theorem at_most_one_level (ω : Fin 2 → Bool) :
    ∀ i ∈ present ω, ∀ j ∈ present ω, i.1 = j.1 → i = j := by
  rintro ⟨k, s⟩ - ⟨k', s'⟩ - (h : k = k')
  subst h
  rw [Subsingleton.elim s s']

private theorem independent_model :
    ∫ ω, combinedDisability (fun i => weight i.1 i.2) (present ω) ∂law =
        1 - ∏ k, (1 - yld (prevalence k) (weight k) / 1000) ∧
      ∑ k, comorbidityAdjustedYLD law 1000 present weight k =
        1000 * (1 - ∏ k, (1 - yld (prevalence k) (weight k) / 1000)) :=
  integral_combinedDisability_of_iIndepFun measurable_present (fun _ _ => by norm_num [weight])
    prob_present iIndepFun_present (ae_of_all _ at_most_one_level)

private theorem yld_cause (k : Fin 2) : yld (prevalence k) (weight k) = 250 := by
  simp [yld, prevalence, weight]
  norm_num

example : ∫ ω, combinedDisability (fun i => weight i.1 i.2) (present ω) ∂law = 7 / 16 := by
  rw [independent_model.1]
  simp [yld_cause]
  norm_num

example : ∑ k, comorbidityAdjustedYLD law 1000 present weight k = 437.5 := by
  rw [independent_model.2]
  simp [yld_cause]
  norm_num

-- Each cause's adjusted YLD is at most its unadjusted `250` ...
example (k : Fin 2) : comorbidityAdjustedYLD law 1000 present weight k ≤ 250 := by
  rw [← yld_cause k]
  exact (comorbidityAdjustedYLD_le_yld measurable_present
    (fun _ _ => by norm_num [weight]) (by norm_num) (prob_present k)).1

-- ... and they are not both equal to it, since the two causes co-occur.
example : ¬ ∀ k, comorbidityAdjustedYLD law 1000 present weight k = 250 := by
  intro h
  have := independent_model.2
  simp only [h, yld_cause, Fin.sum_univ_two, Fin.prod_univ_two] at this
  norm_num at this

end Domains.Biology.Epidemiology.YearsLivedWithDisability.Tests
