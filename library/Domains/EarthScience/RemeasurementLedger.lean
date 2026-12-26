/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.EarthScience.FixedAreaTally
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-!
# Volume change on a remeasured forest plot

Two fixed-area tallies identify the surviving stems by ID. The endpoint ledger needs an
independent classification of the exits; a missing ID alone does not tell us why a stem left.
-/

public section

namespace EarthScience

open MeasureTheory WantedExt.EarthScience.FixedAreaTallyWanted
open scoped NNReal ENNReal

open Classical in
/-- Compare two finite tallies of one measurable plot of finite horizontal area. The records
`first` and `last` use common stem IDs, a single eligibility rule (including the size cutoff),
a reference-point convention and one real-valued estimate of live stem volume in m³ per record.
Only eligible stems in the footprint contribute; an absent stem is recorded as ineligible.

Suppose the deaths and removals are disjoint and account for exactly the IDs lost from the
initial tally. The change in total volume equals survivor growth (the sum of individual volume
changes on IDs in both tallies) plus ingrowth (ending volume of entrants), less the initial
volumes of deaths and removals. Entry can reflect crossing the cutoff. This identity concerns
the two endpoints, not growth before exit or an estimate for the whole stand.

Source: [Roesch, Green and Scott, *New Compatible Estimators for Survivor Growth and Ingrowth
from Remeasured Horizontal Point Samples* (pp. 281–282, opening balance and tree
categories)][roesch1989compatible]. The fixed-plot sum identity is derived here, not a
point-sampling estimator. For the volume and plot conventions see [DuPlissis et al.,
*Woodland Stewardship* (3rd ed., ch. 2, Tree Volume and Stand Measurements)][duplissis2019]. -/
lemma remeasurement_ledger {PlotId StemId Record : Type*}
    (plotId : PlotId) (footprint : Set (ℝ × ℝ)) (area : ℝ≥0)
    (hmeas : MeasurableSet footprint) (harea : volume footprint = (area : ℝ≥0∞))
    (eligible : Record → Prop) (point : Record → ℝ × ℝ) (vol : Record → ℝ)
    (first last : StemId → Record)
    (h₀ : Set.Finite {i | eligible (first i) ∧ point (first i) ∈ footprint})
    (h₁ : Set.Finite {i | eligible (last i) ∧ point (last i) ∈ footprint})
    (deaths removals : Finset StemId) (hdisj : Disjoint deaths removals) :
    let initial := (fixedAreaTally plotId footprint area hmeas harea
      (eligible ∘ first) (point ∘ first) h₀).val.2.2
    let final := (fixedAreaTally plotId footprint area hmeas harea
      (eligible ∘ last) (point ∘ last) h₁).val.2.2
    initial \ final = deaths ∪ removals →
      (∑ i ∈ final, vol (last i)) - (∑ i ∈ initial, vol (first i)) =
        (∑ i ∈ initial ∩ final, (vol (last i) - vol (first i))) +
          (∑ i ∈ final \ initial, vol (last i)) -
          (∑ i ∈ deaths, vol (first i)) - (∑ i ∈ removals, vol (first i)) := by
  intro initial final hexits
  have start := Finset.sum_sdiff (f := fun i => vol (first i))
    (show initial ∩ final ⊆ initial from Finset.inter_subset_left)
  have finish := Finset.sum_sdiff (f := fun i => vol (last i))
    (show initial ∩ final ⊆ final from Finset.inter_subset_right)
  rw [Finset.sdiff_inter_self_left, hexits, Finset.sum_union hdisj] at start
  rw [Finset.sdiff_inter_self_right] at finish
  rw [← finish, ← start, Finset.sum_sub_distrib]
  abel

end EarthScience
