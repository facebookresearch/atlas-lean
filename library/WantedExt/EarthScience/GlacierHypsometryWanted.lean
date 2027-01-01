/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Binned glacier hypsometry
-/

namespace WantedExt.EarthScience

open MeasureTheory
open scoped ENNReal

/-- **Binned glacier hypsometry.** Fix a glacier's horizontal footprint $G$ in the plane
and a real surface elevation map $z$ in a common datum at the same date. For a finite family
of elevation intervals $I_i$, the bands $G_i = G \cap z^{-1}(I_i)$ must be pairwise disjoint,
cover $G$ and be measurable with finite positive planar Lebesgue area. The indices run over
occupied bands, whether or not they contain a stake.

Return the band areas $A_i > 0$, the footprint area $A = \sum_i A_i$ and the area fractions
$w_i = A_i / A$. For nonempty $G$, $A > 0$ and $\sum_i w_i = 1$. For the empty footprint
the family is empty, the total is zero and there are no fractions to evaluate.

Source: [J. G. Cogley et al., *Glossary of Glacier Mass Balance and Related Terms*
(Area-altitude distribution, p. 25; Hypsometry, p. 51)][cogley2011glossary] (not read; unverified).
The finite-band normalization is part of this definition, not attributed to the glossary. -/
public def_wanted glacierHypsometry {ι : Type*} [Fintype ι]
    (G : Set (ℝ × ℝ)) (z : ℝ × ℝ → ℝ) (I : ι → {s : Set ℝ // s.OrdConnected}) :
    let band := fun i => G ∩ z ⁻¹' (I i).val
    Pairwise (fun i j => Disjoint (band i) (band j)) →
    (⋃ i, band i) = G →
    (∀ i, MeasurableSet (band i)) →
    (∀ i, 0 < volume (band i) ∧ volume (band i) < ∞) →
    {data : (ι → ℝ) × ℝ × (ι → ℝ) //
      let (area, total, weight) := data
      (∀ i, area i = volume.real (band i) ∧ 0 < area i) ∧
      total = volume.real G ∧ total = ∑ i, area i ∧
      (∀ i, weight i = area i / total) ∧
      (G.Nonempty → 0 < total ∧ ∑ i, weight i = 1)}

end WantedExt.EarthScience
