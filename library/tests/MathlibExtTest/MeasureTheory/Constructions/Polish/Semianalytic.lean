/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Constructions.Polish.Semianalytic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Tests for lower and upper semianalytic functions -/

open MeasureTheory Set

namespace MathlibExtTest.MeasureTheory.Constructions.Polish.Semianalytic

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] {D : Set X}

/-- A constant function on an analytic set is lower semianalytic: each sublevel set is `D` or
empty. -/
example (hD : AnalyticSet D) (a : EReal) : LowerSemianalytic hD (fun _ ↦ a) := by
  intro c
  by_cases h : a < c
  · simpa [h] using hD
  · simpa [h] using analyticSet_empty

/-- A constant function on an analytic set is upper semianalytic. -/
example (hD : AnalyticSet D) (a : EReal) : UpperSemianalytic hD (fun _ ↦ a) := by
  intro c
  by_cases h : (c : EReal) < a
  · simpa [h] using hD
  · simpa [h] using analyticSet_empty

/-- Negation exchanges the two notions, which tests the strict inequalities and their
directions: `c < -f x` holds exactly when `f x < -c`. -/
example (hD : AnalyticSet D) (f : D → EReal) :
    LowerSemianalytic hD f ↔ UpperSemianalytic hD (fun x ↦ -f x) := by
  have key : ∀ c : ℝ, {x : D | (c : EReal) < -f x} = {x : D | f x < ((-c : ℝ) : EReal)} := by
    intro c
    ext x
    simp [EReal.lt_neg_comm]
  constructor
  · intro h c
    rw [key c]
    exact h (-c)
  · intro h c
    have := h (-c)
    rwa [key (-c), neg_neg] at this

variable [MeasurableSpace X] [BorelSpace X]

/-- On a whole Polish space, every Borel-measurable function is lower semianalytic. -/
example (f : ↥(univ : Set X) → EReal) (hf : Measurable f) :
    LowerSemianalytic MeasurableSet.univ.analyticSet f := fun _ ↦
  (MeasurableSet.univ.subtype_image (hf measurableSet_Iio)).analyticSet

/-- On a whole Polish space, every Borel-measurable function is upper semianalytic. -/
example (f : ↥(univ : Set X) → EReal) (hf : Measurable f) :
    UpperSemianalytic MeasurableSet.univ.analyticSet f := fun _ ↦
  (MeasurableSet.univ.subtype_image (hf measurableSet_Ioi)).analyticSet

/-- The hypotheses are satisfiable: the identity of the real line, read in `[-∞, ∞]`, is lower
semianalytic on the whole line. -/
example : LowerSemianalytic (MeasurableSet.univ (α := ℝ)).analyticSet
    (fun x ↦ ((x : ℝ) : EReal)) := fun _ ↦
  (MeasurableSet.univ.subtype_image
    ((measurable_subtype_coe.coe_real_ereal) measurableSet_Iio)).analyticSet

end MathlibExtTest.MeasureTheory.Constructions.Polish.Semianalytic
