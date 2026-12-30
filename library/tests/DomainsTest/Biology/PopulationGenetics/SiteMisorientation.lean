/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.SiteMisorientation

/-!
# Misorientation of a segregating site checks

The law of the recorded count at error probability `0` and `1`, its two masses, and the case where
both assignments record the same count. For the spectra, exchanging the labels at every site
exchanges the classes `i` and `n - i`; one sample of four copies has one of three sites misoriented.
-/

open MeasureTheory ProbabilityTheory

namespace DomainsTest.Biology.PopulationGenetics.SiteMisorientation

open Domains.Biology.PopulationGenetics.SiteMisorientation
open Domains.Biology.PopulationGenetics.SiteMisorientation.Internal

variable {n : ℕ}

private lemma misorientedCount_ne {j : SegregatingCount n} (h : 2 * (j : ℕ) ≠ n) :
    misorientedCount j ≠ j := by
  intro e
  have hj := j.2
  have := congrArg Subtype.val e
  rw [Set.mem_Ico] at hj
  simp only [misorientedCount] at this
  omega

-- Without error the true count is recorded, and with certain error the count `n - j` is.
example (j : SegregatingCount n) :
    recordedCountLaw 0 j = Measure.dirac j ∧
      recordedCountLaw 1 j = Measure.dirac (misorientedCount j) :=
  ⟨bernoulliMeasure_zero _ _, bernoulliMeasure_one _ _⟩

-- When `n - j ≠ j`, the true count has mass `1 - ε` and the misoriented count has mass `ε`.
example (ε : unitInterval) {j : SegregatingCount n} (h : 2 * (j : ℕ) ≠ n) :
    (recordedCountLaw ε j).real {j} = 1 - ε ∧
      (recordedCountLaw ε j).real {misorientedCount j} = ε :=
  ⟨bernoulliMeasure_real_apply_of_notMem_of_mem ε (.singleton j) (misorientedCount_ne h) rfl,
    bernoulliMeasure_real_apply_of_mem_of_notMem ε (.singleton _) rfl (misorientedCount_ne h).symm⟩

-- With `n - j = j`, as for two gene copies, both assignments record the same count.
example (ε : unitInterval) {j : SegregatingCount n} (h : 2 * (j : ℕ) = n) :
    recordedCountLaw ε j = Measure.dirac j := by
  have : misorientedCount j = j := Subtype.ext (by simp only [misorientedCount]; omega)
  rw [recordedCountLaw, this, bernoulliMeasure_self_eq_dirac]

-- The law is the image of the law of the event that the assignment is wrong.
example (ε : unitInterval) (j : SegregatingCount n) :
    (bernoulliMeasure true false ε).map (fun wrong => if wrong then misorientedCount j else j) =
      recordedCountLaw ε j := by
  simp [recordedCountLaw]

-- Exchanging the labels at every site exchanges the classes `i` and `n - i`.
example {ι : Type*} [Fintype ι] (j : ι → SegregatingCount n) {i : ℕ} (hi : i ∈ Set.Ico 1 n) :
    unfoldedSpectrum (fun s => misorientedCount (j s)) i = unfoldedSpectrum j (n - i) := by
  unfold unfoldedSpectrum
  congr 1
  ext s
  have hj := (j s).2
  rw [Set.mem_Ico] at hi hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [misorientedCount]
  omega

-- Three sites with derived counts `1, 1, 3` among four copies; the second is misoriented.
example : let j : Fin 3 → SegregatingCount 4 := ![⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩]
    let r : Fin 3 → SegregatingCount 4 := ![j 0, misorientedCount (j 1), j 2]
    (unfoldedSpectrum j 1, unfoldedSpectrum j 2, unfoldedSpectrum j 3) = (2, 0, 1) ∧
      (unfoldedSpectrum r 1, unfoldedSpectrum r 2, unfoldedSpectrum r 3) = (1, 0, 2) := by
  decide

end DomainsTest.Biology.PopulationGenetics.SiteMisorientation
