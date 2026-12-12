/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Physics.MeanAbsorbedDose
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.VectorMeasure.Basic

/-!
# Tests for mean absorbed dose

`WantedExt.Physics.mean_absorbed_dose` is applied to two singleton parts with masses
2 and 3. Unequal positive energies and mixed-sign energies exercise all four conclusions.

## Main results

* `MathlibExtTest.Physics.MeanAbsorbedDose.mass`
* `MathlibExtTest.Physics.MeanAbsorbedDose.energy`
* `MathlibExtTest.Physics.MeanAbsorbedDose.positive_energies`
* `MathlibExtTest.Physics.MeanAbsorbedDose.signed_energies`

## References

D. L. Bailey, J. L. Humm, A. Todd-Pokropek and A. van Aswegen (eds.),
*Nuclear Medicine Physics: A Handbook for Teachers and Students*, IAEA (2014),
§3.2.3, equation (3.1), and §1.1.10, Table 1.2.
https://www-pub.iaea.org/MTCD/Publications/PDF/Pub1617web-1294055.pdf
-/

open MeasureTheory WantedExt.Physics
public section

open scoped BigOperators NNReal

namespace MathlibExtTest.Physics.MeanAbsorbedDose

/-- `MathlibExtTest.Physics.MeanAbsorbedDose.mass` gives the two singleton parts
masses of two and three kilograms. -/
noncomputable def mass : Measure Bool :=
  (2 : ℝ≥0) • Measure.dirac false + (3 : ℝ≥0) • Measure.dirac true

/-- `MathlibExtTest.Physics.MeanAbsorbedDose.energy` assigns signed mean imparted
energies to the two singleton parts. -/
noncomputable def energy (a b : ℝ) : SignedMeasure Bool :=
  VectorMeasure.dirac false a + VectorMeasure.dirac true b

private lemma mass_singleton (i : Bool) :
    mass.real {i} = if i then 3 else 2 := by
  cases i <;> norm_num [mass, Measure.real, add_apply, smul_apply,
    Measure.dirac_apply', MeasurableSet.of_discrete, Set.indicator]

private lemma mass_univ : mass.real Set.univ = 5 := by
  norm_num [mass, Measure.real, add_apply, smul_apply]

private lemma two_parts (a b : ℝ) :
    mass.real {false} + mass.real {true} = mass.real Set.univ ∧
    energy a b {false} + energy a b {true} = energy a b Set.univ ∧
    meanAbsorbedDose (energy a b Set.univ) (mass.real Set.univ) =
      (mass.real {false} * meanAbsorbedDose (energy a b {false}) (mass.real {false}) +
        mass.real {true} * meanAbsorbedDose (energy a b {true}) (mass.real {true})) /
        (mass.real {false} + mass.real {true}) ∧
    meanAbsorbedDose (energy a b Set.univ) (mass.real Set.univ) =
      (mass.real {false} / mass.real Set.univ) *
        meanAbsorbedDose (energy a b {false}) (mass.real {false}) +
      (mass.real {true} / mass.real Set.univ) *
        meanAbsorbedDose (energy a b {true}) (mass.real {true}) := by
  have hm : IsFiniteMeasure mass := ⟨by norm_num [mass, add_apply, smul_apply]⟩
  have h := mean_absorbed_dose mass (energy a b) Set.univ MeasurableSet.univ
    (by rw [mass_univ]; norm_num) Bool Finset.univ (fun i => {i})
    (fun _ _ => MeasurableSet.of_discrete)
    (by intro i _ j _ hij; exact Set.disjoint_singleton.mpr hij)
    (by ext i; simp)
    (by intro i _; rw [mass_singleton]; cases i <;> norm_num)
  simpa only [Fintype.sum_bool, add_comm] using h

/-- `MathlibExtTest.Physics.MeanAbsorbedDose.positive_energies` checks mass and energy
additivity and both weighted forms for unequal positive part doses. -/
theorem positive_energies :
    mass.real {false} + mass.real {true} = mass.real Set.univ ∧
    energy 4 9 {false} + energy 4 9 {true} = energy 4 9 Set.univ ∧
    meanAbsorbedDose (energy 4 9 Set.univ) (mass.real Set.univ) =
      (mass.real {false} * meanAbsorbedDose (energy 4 9 {false}) (mass.real {false}) +
        mass.real {true} * meanAbsorbedDose (energy 4 9 {true}) (mass.real {true})) /
        (mass.real {false} + mass.real {true}) ∧
    meanAbsorbedDose (energy 4 9 Set.univ) (mass.real Set.univ) =
      (mass.real {false} / mass.real Set.univ) *
        meanAbsorbedDose (energy 4 9 {false}) (mass.real {false}) +
      (mass.real {true} / mass.real Set.univ) *
        meanAbsorbedDose (energy 4 9 {true}) (mass.real {true}) := by
  exact two_parts 4 9

/-- `MathlibExtTest.Physics.MeanAbsorbedDose.signed_energies` checks mass and energy
additivity and both weighted forms with a negative and a positive part energy. -/
theorem signed_energies :
    mass.real {false} + mass.real {true} = mass.real Set.univ ∧
    energy (-4) 9 {false} + energy (-4) 9 {true} = energy (-4) 9 Set.univ ∧
    meanAbsorbedDose (energy (-4) 9 Set.univ) (mass.real Set.univ) =
      (mass.real {false} * meanAbsorbedDose (energy (-4) 9 {false}) (mass.real {false}) +
        mass.real {true} * meanAbsorbedDose (energy (-4) 9 {true}) (mass.real {true})) /
        (mass.real {false} + mass.real {true}) ∧
    meanAbsorbedDose (energy (-4) 9 Set.univ) (mass.real Set.univ) =
      (mass.real {false} / mass.real Set.univ) *
        meanAbsorbedDose (energy (-4) 9 {false}) (mass.real {false}) +
      (mass.real {true} / mass.real Set.univ) *
        meanAbsorbedDose (energy (-4) 9 {true}) (mass.real {true}) := by
  exact two_parts (-4) 9

end MathlibExtTest.Physics.MeanAbsorbedDose
