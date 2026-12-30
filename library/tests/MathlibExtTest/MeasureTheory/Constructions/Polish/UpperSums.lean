/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Constructions.Polish.UpperSums

open MeasureTheory Set

-- Apply both clauses to the identity function on the real line.
example : UpperSemianalytic (MeasurableSet.univ.analyticSet : AnalyticSet (univ : Set ℝ))
    (fun x => ↑(x.val + x.val)) := by
  obtain ⟨meas, add⟩ := UpperSums.both (univ : Set ℝ) MeasurableSet.univ.analyticSet
  exact add Subtype.val Subtype.val (meas id measurable_id) (meas id measurable_id)

-- On an arbitrary analytic domain the strict superlevel set is analytic in the ambient space.
example {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {D : Set X} (hD : AnalyticSet D) (f : D → ℝ) (hf : UpperSemianalytic hD (fun x => ↑(f x))) :
    AnalyticSet (Subtype.val '' {x : D | 0 < f x + f x}) := by
  simpa using (UpperSums.both D hD).2 f f hf hf 0
