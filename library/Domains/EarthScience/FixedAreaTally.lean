/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Fixed-area plot tally

The plot record of a fixed-area forest-inventory plot: its ID, its horizontal area and the finite
set of eligible stems whose reference points lie in the plot footprint.
-/

@[expose] public section

namespace WantedExt.EarthScience.FixedAreaTallyWanted

open MeasureTheory
open scoped NNReal ENNReal

/-- A fixed-area tally records the plot ID, its horizontal area, and exactly the eligible stem
IDs whose reference points lie in the specified footprint. Horizontal coordinates are in metres,
so `plotArea` is in square metres. The measurable footprint and its finite area are specified
before the eligibility and reference-point observations; the same footprint applies to every
stem, independently of tree size. Eligibility includes the chosen fork and diameter conventions;
footprint membership specifies the boundary convention. The qualifying set is assumed finite.
The plot ID and area are retained even when no stem qualifies.

Sources: DuPlissis et al., *Woodland Stewardship*, 3rd ed., ch. 2, "Stand Measurements",
fixed-radius and variable-radius plot paragraphs and Fig. 2-5,
https://open.lib.umn.edu/woodlandstewardship/chapter/conducting-a-woodland-inventory/;
FAO, *National Forest Inventory Field Manual: Template*, §6.2.1 and §6.4, Fig. 20,
https://www.fao.org/4/ae578e/AE578E06.htm;
University of Minnesota Duluth, "Sampling Trees", "Density" and the 10 m by 10 m plot,
https://wormwatch.d.umn.edu/research/research-methods/sampling-trees. -/
@[nolint unusedArguments]
public noncomputable def fixedAreaTally {PlotId StemId : Type*}
    (plotId : PlotId) (footprint : Set (ℝ × ℝ)) (plotArea : ℝ≥0)
    (hmeasurable : MeasurableSet footprint)
    (harea : volume footprint = (plotArea : ℝ≥0∞))
    (eligible : StemId → Prop) (referencePoint : StemId → ℝ × ℝ)
    (hfinite : Set.Finite {stem | eligible stem ∧ referencePoint stem ∈ footprint}) :
    {result : PlotId × ℝ≥0 × Finset StemId //
      result.1 = plotId ∧ result.2.1 = plotArea ∧
        ∀ stem : StemId, stem ∈ result.2.2 ↔ eligible stem ∧ referencePoint stem ∈ footprint} :=
  ⟨(plotId, plotArea, hfinite.toFinset), rfl, rfl, fun stem => by simp⟩

end WantedExt.EarthScience.FixedAreaTallyWanted
