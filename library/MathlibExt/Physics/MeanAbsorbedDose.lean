/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.VectorMeasure.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.VectorMeasure.Basic

/-!
# Mean absorbed dose in a tissue

`WantedExt.Physics.meanAbsorbedDose` is mean imparted energy divided by mass.
For a measurable region of positive mass, a finite mass measure, a signed energy measure,
and a finite disjoint measurable partition covering the region with positive part masses,
`WantedExt.Physics.mean_absorbed_dose` proves mass and energy additivity and both
mass-weighted dose formulas using finite additivity and cancellation of the part masses.

## Main results

* `WantedExt.Physics.meanAbsorbedDose`
* `WantedExt.Physics.mean_absorbed_dose`

## References

D. L. Bailey, J. L. Humm, A. Todd-Pokropek and A. van Aswegen (eds.),
*Nuclear Medicine Physics: A Handbook for Teachers and Students*, IAEA (2014),
§3.2.3, equation (3.1), and §1.1.10, Table 1.2.
https://www-pub.iaea.org/MTCD/Publications/PDF/Pub1617web-1294055.pdf
-/

open scoped BigOperators
open MeasureTheory

namespace WantedExt.Physics

/-- Mean energy imparted by ionizing radiation over a stated exposure divided by mass.
Energy is expressed in joules, mass in kilograms, and mean absorbed dose in grays:
one gray is one joule per kilogram. The physical definition applies to positive mass. -/
public noncomputable def meanAbsorbedDose (ε m : ℝ) : ℝ := ε / m

/-- Let `T` be a tissue or material region with positive mass. Model mass by the
finite measure `mass` and mean energy imparted by ionizing radiation over the stated exposure
by the signed measure `energy`. Thus the whole-region quantities are `mass.real T` kilograms
and `energy T` joules, and its mean absorbed dose is `meanAbsorbedDose (energy T) (mass.real T)`.

For every finite disjoint partition `part` covering `T`, with measurable parts of positive
mass, the part masses and mean imparted energies add to those of `T`. Consequently the
whole-region dose is the mass-weighted average of the part doses, in both normalized forms.
Measurability and finiteness make these set-function quantities well-defined as real numbers.
Positive whole-region mass excludes an empty partition. This is a regional mean; it does not
assert equality with the dose at any specified point.

The hypothesis `_hmT : 0 < mass.real T` is retained with a leading underscore so the whole-region
mass denominator `mass.real T` is strictly positive and excludes empty partitions.

The IAEA handbook assumes a measurable region `T`; the broader statement omitting the redundant
standalone measurability hypothesis on `T` (implied by its finite measurable partition) is
derived here.

Source: D. L. Bailey, J. L. Humm, A. Todd-Pokropek and A. van Aswegen (eds.),
*Nuclear Medicine Physics: A Handbook for Teachers and Students*, IAEA (2014),
§3.2.3, equation (3.1), and §1.1.10, Table 1.2.
https://www-pub.iaea.org/MTCD/Publications/PDF/Pub1617web-1294055.pdf -/
public theorem mean_absorbed_dose {X : Type*} [MeasurableSpace X]
    (mass : Measure X) [IsFiniteMeasure mass] (energy : SignedMeasure X)
    (T : Set X) (_hmT : 0 < mass.real T) :
    ∀ (ι : Type*) (s : Finset ι) (part : ι → Set X)
      (hmeasurable : ∀ i ∈ s, MeasurableSet (part i))
      (hdisjoint : (s : Set ι).PairwiseDisjoint part)
      (hcover : (⋃ i ∈ s, part i) = T)
      (hpositive : ∀ i ∈ s, 0 < mass.real (part i)),
      (∑ i ∈ s, mass.real (part i)) = mass.real T ∧
      (∑ i ∈ s, energy (part i)) = energy T ∧
      meanAbsorbedDose (energy T) (mass.real T) =
        (∑ i ∈ s, mass.real (part i) *
          meanAbsorbedDose (energy (part i)) (mass.real (part i))) /
          (∑ i ∈ s, mass.real (part i)) ∧
      meanAbsorbedDose (energy T) (mass.real T) =
        ∑ i ∈ s, (mass.real (part i) / mass.real T) *
          meanAbsorbedDose (energy (part i)) (mass.real (part i))
    := by
  intro ι s part hmeasurable hdisjoint hcover hpositive
  have hmass : (∑ i ∈ s, mass.real (part i)) = mass.real T := by
    simpa only [hcover] using
      (measureReal_biUnion_finset (μ := mass) hdisjoint hmeasurable).symm
  have henergy : (∑ i ∈ s, energy (part i)) = energy T := by
    simpa only [hcover] using (energy.of_biUnion_finset hdisjoint hmeasurable).symm
  have hweighted : (∑ i ∈ s, mass.real (part i) *
      meanAbsorbedDose (energy (part i)) (mass.real (part i))) = energy T := by
    calc
      _ = ∑ i ∈ s, energy (part i) := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp only [meanAbsorbedDose]
        exact mul_div_cancel₀ _ (ne_of_gt (hpositive i hi))
      _ = energy T := henergy
  refine ⟨hmass, henergy, ?_, ?_⟩
  · rw [hweighted, hmass, meanAbsorbedDose]
  · rw [meanAbsorbedDose, ← henergy, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [meanAbsorbedDose]
    rw [div_mul_div_comm, mul_comm (mass.real (part i)),
      mul_div_mul_right _ _ (ne_of_gt (hpositive i hi))]

end WantedExt.Physics
