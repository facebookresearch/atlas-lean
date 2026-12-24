/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ComparativeContainmentUnitWeightsMemNP

/-!
# COMPARATIVE CONTAINMENT with unit weights NP membership tests

The tests decide a yes-instance, a no-instance, the yes-instance with the size of the ground set
written in a noncanonical binary form, a feasible instance with a weight other than 1 and a
feasible instance whose member repeats an element written in two binary forms, and they extract
the verifier that NP membership provides, which accepts both forms of the yes-instance and rejects
the no-instance and the instance with the repeated element. The extraction follows the tests of
`ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.ComparativeContainmentUnitWeightsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ComparativeContainment
  (ComparativeContainmentFeasible WeightedSubsetWellFormed)
open MetaMathlibExt.Complexity.NPComplete.ComparativeContainmentUnitWeights

-- `X = {0, 1}`, `R = {{0, 1}, {0, 1}}` and `S = {{0}, {1}, ∅, ∅, ∅}`, all of weight 1:
-- `Y = {0}` lies in 2 members of `R` and 1 member of `S`, while `Y = ∅` lies in 2 and 5.
private abbrev yesUnit : ComparativeContainmentUnitWeightsInstance :=
  (2, [([0, 1], 1), ([0, 1], 1)], [([0], 1), ([1], 1), ([], 1), ([], 1), ([], 1)])

private theorem yesUnit_accepted :
    comparativeContainmentUnitWeightsDec (bitEncode yesUnit) = true := by
  classical
  have hw : WellFormed yesUnit := by
    unfold WellFormed MetaMathlibExt.Complexity.NPComplete.ComparativeContainment.WellFormed
      WeightedSubsetWellFormed
    decide
  have hf : ComparativeContainmentUnitWeightsFeasible yesUnit := ⟨{0}, by decide⟩
  simp [comparativeContainmentUnitWeightsDec, hw, hf]

-- `X = {0}`, `R = {{0}}` and `S = {∅, {0}, {0}}`, all of weight 1: `Y = ∅` lies in 1 member of
-- `R` and 3 members of `S`, and `Y = {0}` in 1 and 2. This is the no-instance of the tests of
-- `ComparativeContainmentUnitWeightsDefs`.
private abbrev noUnit : ComparativeContainmentUnitWeightsInstance :=
  (1, [([0], 1)], [([], 1), ([0], 1), ([0], 1)])

private theorem noUnit_rejected :
    comparativeContainmentUnitWeightsDec (bitEncode noUnit) = false := by
  classical
  have hf : ¬ ComparativeContainmentUnitWeightsFeasible noUnit := by
    unfold ComparativeContainmentUnitWeightsFeasible ComparativeContainmentFeasible; decide
  simp [comparativeContainmentUnitWeightsDec, hf]

-- The bit string of `yesUnit` with the size `2` of `X` written as the one bit `false`, which the
-- binary decoder also reads as `2`, instead of its canonical form.
private def yesUnitRaw : List Bool :=
  delimit [false] ++ bitEncode yesUnit.2

example : yesUnitRaw ≠ bitEncode yesUnit := by decide

private theorem yesUnitRaw_accepted : comparativeContainmentUnitWeightsDec yesUnitRaw = true := by
  have hd : bitDecode (α := ComparativeContainmentUnitWeightsInstance) yesUnitRaw = some yesUnit :=
    by decide
  rw [← yesUnit_accepted]
  simp [comparativeContainmentUnitWeightsDec, hd]

-- A weight other than 1 makes the instance malformed, although `Y = ∅` lies in members of `R`
-- of total weight 2 and in no member of `S`.
example : comparativeContainmentUnitWeightsDec
    (bitEncode ((1, [([0], 2)], []) : ComparativeContainmentUnitWeightsInstance)) = false := by
  classical
  have hw : ¬ WellFormed ((1, [([0], 2)], []) : ComparativeContainmentUnitWeightsInstance) := by
    unfold WellFormed MetaMathlibExt.Complexity.NPComplete.ComparativeContainment.WellFormed
      WeightedSubsetWellFormed
    decide
  simp [comparativeContainmentUnitWeightsDec, hw]

-- The member `{2, 2}` of `R`, with its first element `2` written in canonical form and its second
-- as the one bit `false`, which the binary decoder also reads as `2`: the instance `(3, R, ∅)`
-- repeats an element, so it is malformed, although `Y = ∅` lies in 1 member of `R` and in no
-- member of `S`.
private abbrev repeated : ComparativeContainmentUnitWeightsInstance := (3, [([2, 2], 1)], [])

private def repeatedRaw : List Bool :=
  delimit (bitEncode (3 : ℕ)) ++
    delimit (delimit (delimit (delimit (bitEncode (2 : ℕ)) ++ delimit [false]) ++
      bitEncode (1 : ℕ)))

example : repeatedRaw ≠ bitEncode repeated := by decide

private theorem repeatedRaw_rejected :
    comparativeContainmentUnitWeightsDec repeatedRaw = false := by
  classical
  have hd : bitDecode (α := ComparativeContainmentUnitWeightsInstance) repeatedRaw =
      some repeated := by decide
  have hw : ¬ WellFormed repeated := by
    unfold WellFormed MetaMathlibExt.Complexity.NPComplete.ComparativeContainment.WellFormed
      WeightedSubsetWellFormed
    decide
  simp [comparativeContainmentUnitWeightsDec, hd, hw]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool,
      w.length ≤ p.eval (bitEncode yesUnit).length ∧ R (bitEncode yesUnit, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval yesUnitRaw.length ∧ R (yesUnitRaw, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode noUnit).length →
      R (bitEncode noUnit, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval repeatedRaw.length → R (repeatedRaw, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := comparativeContainmentUnitWeights_mem_NP
  refine ⟨p, R, hR, (h _).mp yesUnit_accepted, (h _).mp yesUnitRaw_accepted, fun w hw => ?_,
    fun w hw => ?_⟩
  · cases hr : R (bitEncode noUnit, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [noUnit_rejected] at ha
      contradiction
  · cases hr : R (repeatedRaw, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [repeatedRaw_rejected] at ha
      contradiction

end CSLibExtTest.Complexity.NPComplete.ComparativeContainmentUnitWeightsMemNP
