/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MarkovMultiplicativeProcessWithReset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A two-type reset chain with an explicit stationary joint distribution -/

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Economics.MarkovMultiplicativeProcessWithResetWanted
open scoped ENNReal

namespace DomainsTest.Economics.MarkovMultiplicativeProcessWithReset

private def two : Positive := ⟨2, by norm_num⟩
private noncomputable def half : Positive := ⟨1 / 2, by norm_num⟩

-- Always propose the other type; every reset returns to type zero and size one.
private noncomputable def data : ResetData 2 where
  proposal i j := if i = j then 0 else 1
  proposal_stochastic := Matrix.mem_rowStochastic_iff_sum.mpr ⟨by
    intro i j; split_ifs <;> norm_num, by intro i; fin_cases i <;> norm_num [Fin.sum_univ_two]⟩
  survival i _ := if i = 0 then 1 / 4 else 1 / 2
  survival_mem i _ := by fin_cases i <;> constructor <;> norm_num
  resetTypes := ⟨Measure.dirac 0, inferInstance⟩
  growth i _ := ⟨Measure.dirac (if i = 0 then two else half), inferInstance⟩

private noncomputable abbrev model := markovMultiplicativeProcessWithReset 2 data
private noncomputable abbrev K := model.val.kernel
private def x : State 2 := (resetSize, 0)
private def y : State 2 := (two, 1)
private lemma from_x (B : Set (State 2)) (hB : MeasurableSet B) :
    K x B = ENNReal.ofReal (1 / 4) * B.indicator 1 y +
      ENNReal.ofReal (3 / 4) * B.indicator 1 x := by
  change model.val.kernel (resetSize, 0) B = _
  rw [model.property.1.2 resetSize 0 B hB, Fin.sum_univ_two]
  have hg : grow two resetSize = two := Subtype.ext (by simp [grow, resetSize])
  classical
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;>
    simp_all [data, Measure.dirac_apply, Set.indicator_apply, x, y] <;> norm_num

-- From y both branches coalesce at x, despite positive probabilities of survival and reset.
private lemma from_y (B : Set (State 2)) (hB : MeasurableSet B) : K y B = B.indicator 1 x := by
  change model.val.kernel (two, 1) B = _
  rw [model.property.1.2 two 1 B hB, Fin.sum_univ_two]
  have hg : grow half two = resetSize := Subtype.ext (by norm_num [grow, half, two, resetSize])
  have hsum : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 - 1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  classical
  by_cases hx : x ∈ B <;> simp_all [data, Measure.dirac_apply, Set.indicator_apply, x]

private noncomputable def mix : Measure (State 2) :=
  ENNReal.ofReal (4 / 5) • Measure.dirac x + ENNReal.ofReal (1 / 5) • Measure.dirac y
private lemma mix_apply (B : Set (State 2)) : mix B =
    ENNReal.ofReal (4 / 5) * B.indicator 1 x + ENNReal.ofReal (1 / 5) * B.indicator 1 y := by
  simp [mix, Measure.dirac_apply, smul_apply, add_apply, smul_eq_mul]

private noncomputable def stationary : ProbabilityMeasure (State 2) := ⟨mix, ⟨by
  rw [mix_apply]; simp only [indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩⟩

private lemma invariant : IsStationaryLaw K stationary := by
  apply Measure.ext; intro B hB
  rw [Measure.bind_apply hB K.measurable.aemeasurable]
  change (∫⁻ s, K s B ∂mix) = mix B
  rw [mix_apply, mix, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, from_x B hB, from_y B hB]
  simp only [smul_eq_mul, mul_add, ← mul_assoc]
  have h₁ : ENNReal.ofReal (4 / 5) * ENNReal.ofReal (1 / 4) = ENNReal.ofReal (1 / 5) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have h₂ : ENNReal.ofReal (4 / 5) * ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 5) =
      ENNReal.ofReal (4 / 5) := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [h₁, add_assoc, ← add_mul, h₂, add_comm]

example : IsStationaryTypeDistribution data (typeProbabilities stationary) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, types, proj, _⟩ := model.property
  exact (types _).mp (proj stationary invariant)

example : model.val.rate (typeProbabilities stationary) = 7 / 10 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hr⟩ := model.property
  rw [hr]
  have p (i : Fin 2) : typeProbabilities stationary i = if i = 0 then 4 / 5 else 1 / 5 := by
    unfold typeProbabilities
    change (mix _).toReal = _
    rw [mix_apply]; fin_cases i <;> norm_num [x, y, Set.indicator_apply]
  simp [resetRate, resetProbability, Fin.sum_univ_two, p, data]
  norm_num

-- Negative exponents distinguish the two growth laws even though a reset always returns
-- to the same size.
example : model.val.moments 0 1 (-1) = ENNReal.ofReal (1 / 2) ∧
    model.val.moments 1 0 (-1) = 2 := by
  rw [model.property.2.1]
  norm_num [moment, data, lintegral_dirac, Real.rpow_neg_one, two, half]

example : model.val.typeTransition 0 0 = 3 / 4 ∧ data.proposal 0 0 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, ht, _⟩ := model.property
  rw [ht]
  norm_num [actualTypeMatrix, resetProbability, data, Fin.sum_univ_two, Measure.dirac_apply]

-- With two genuinely possible proposals, the reset probability must be averaged over
-- both of them before adding the surviving type-zero mass.
private noncomputable def splitData : ResetData 2 :=
  { data with
    proposal := fun _ _ => 1 / 2
    proposal_stochastic := Matrix.mem_rowStochastic_iff_sum.mpr
      ⟨fun _ _ => by norm_num, fun _ => by norm_num [Fin.sum_univ_two]⟩
    survival := fun _ j => if j = 0 then 1 / 2 else 1 / 4
    survival_mem := fun _ j => by fin_cases j <;> constructor <;> norm_num }

example :
    let m := (markovMultiplicativeProcessWithReset 2 splitData).val
    m.q 0 = 5 / 8 ∧ m.typeTransition 0 0 = 7 / 8 ∧ m.typeTransition 0 1 = 1 / 8 := by
  obtain ⟨_, _, _, _, _, _, _, hq, hP, _⟩ :=
    (markovMultiplicativeProcessWithReset 2 splitData).property
  dsimp only
  rw [hq, hP]
  norm_num [resetProbability, actualTypeMatrix, splitData, data, Fin.sum_univ_two,
    Measure.dirac_apply]

end DomainsTest.Economics.MarkovMultiplicativeProcessWithReset
