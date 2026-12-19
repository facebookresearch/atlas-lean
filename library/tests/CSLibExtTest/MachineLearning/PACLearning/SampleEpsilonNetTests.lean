/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.SampleEpsilonNet
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

namespace Cslib.MachineLearning.PACLearning

open MeasureTheory

private def atFalse : Bool → Bool := Bool.not

private def atTrue : Bool → Bool := id

private def events : ConceptClass Bool Bool := {atFalse, atTrue}

private theorem measurableBoolConcepts (G : ConceptClass Bool Bool) :
    ∀ g ∈ G, Measurable g := fun g _ => measurable_of_finite g

private theorem atFalse_mass : (Measure.dirac false).real (atFalse ⁻¹' {true}) = 1 := by
  apply Measure.dirac_real_apply_of_mem
  rfl

private theorem atTrue_mass : (Measure.dirac false).real (atTrue ⁻¹' {true}) = 0 := by
  rw [Measure.dirac_real_apply]
  apply Set.indicator_of_notMem
  change false ≠ true
  decide

-- [true, true, false] hits the probability-one event only at the last index.
private theorem lastIndex_hits :
    IsSampleEpsilonNet (Measure.dirac false) events (measurableBoolConcepts _) 1
      (fun i : Fin 3 => i != 2) := by
  refine isSampleEpsilonNet_iff_missed_lt.mpr ⟨zero_lt_one, ?_⟩
  intro g hg hmiss
  rcases (show g = atFalse ∨ g = atTrue by simpa [events] using hg) with rfl | rfl
  · have hhit : atFalse ((2 : Fin 3) != 2) = true := by decide
    exact Bool.noConfusion ((hmiss 2).symm.trans hhit)
  · rw [atTrue_mass]
    exact zero_lt_one

-- [true, true] misses the probability-one event at the exact threshold 1. That event has
-- empirical frequency zero, so measuring heaviness from the sample would give the wrong answer.
example : ¬ IsSampleEpsilonNet (Measure.dirac false) events (measurableBoolConcepts _) 1
    (fun _ : Fin 2 => true) := by
  intro hnet
  have hlight := (isSampleEpsilonNet_iff_missed_lt.mp hnet).2 atFalse (by simp [events])
    (fun _ => rfl)
  rw [atFalse_mass] at hlight
  exact (lt_irrefl _) hlight

-- An empty sample cannot hit the mass-one event in the class at threshold 1.
example (S : Fin 0 → Bool) :
    ¬ IsSampleEpsilonNet (Measure.dirac false) events (measurableBoolConcepts _) 1 S := by
  intro hnet
  obtain ⟨i, _⟩ := hnet.exists_hit (g := atFalse) (by simp [events]) atFalse_mass.ge
  exact Fin.elim0 i

-- The only member of this class has mass 0. The empty sample is a net at a positive threshold,
-- even though the probability-one event outside the class is also missed.
example (S : Fin 0 → Bool) :
    IsSampleEpsilonNet (Measure.dirac false) {atTrue} (measurableBoolConcepts _) 1 S := by
  refine isSampleEpsilonNet_iff_missed_lt.mpr ⟨zero_lt_one, ?_⟩
  intro g hg _
  obtain rfl := Set.mem_singleton_iff.mp hg
  rw [atTrue_mass]
  exact zero_lt_one

-- The page allows thresholds above 1. Both independently computed masses are below 2.
example (S : Fin 0 → Bool) :
    IsSampleEpsilonNet (Measure.dirac false) events (measurableBoolConcepts _) 2 S := by
  refine isSampleEpsilonNet_iff_missed_lt.mpr ⟨zero_lt_two, ?_⟩
  intro g hg _
  rcases (show g = atFalse ∨ g = atTrue by simpa [events] using hg) with rfl | rfl
  · rw [atFalse_mass]
    exact one_lt_two
  · rw [atTrue_mass]
    exact zero_lt_two

-- Even an empty class does not make a zero threshold admissible.
example (S : Fin 0 → Bool) :
    ¬ IsSampleEpsilonNet (Measure.dirac false) ∅ (measurableBoolConcepts _) 0 S :=
  fun hnet => (lt_irrefl _) (isSampleEpsilonNet_iff_missed_lt.mp hnet).1

-- Client: extract an actual occurrence of `false` from the net and a heavy-event certificate.
example : ∃ i : Fin 3, (i != 2) = false := by
  have hg : atFalse ∈ events := by simp [events]
  have hmass : (1 : ℝ) ≤ (Measure.dirac false).real (atFalse ⁻¹' {true}) := atFalse_mass.ge
  obtain ⟨i, hi⟩ := lastIndex_hits.exists_hit hg hmass
  exact ⟨i, by simpa [atFalse] using hi⟩

end Cslib.MachineLearning.PACLearning
