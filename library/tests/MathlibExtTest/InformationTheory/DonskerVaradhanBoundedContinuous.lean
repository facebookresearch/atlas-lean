/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.DonskerVaradhanBoundedContinuous

/-!
# Tests for the Donsker–Varadhan formula over bounded continuous functions
-/

@[expose] public section

open MeasureTheory InformationTheory
open scoped BoundedContinuousFunction
open MathlibExt.InformationTheory.DonskerVaradhan

namespace MathlibExtTest.InformationTheory.DonskerVaradhanBoundedContinuous

/-- For `P = Q` the supremum over bounded continuous functions is `0`. -/
example {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P] :
    (⨆ f : X →ᵇ ℝ, (((∫ x, f x ∂P) - Real.log (∫ x, Real.exp (f x) ∂P) : ℝ) : EReal)) = 0 := by
  rw [← klDiv_eq_iSup_boundedContinuous, klDiv_self]
  simp

/-- Two different Dirac masses on `Bool`: the supremum is `⊤`. -/
example : (⨆ f : Bool →ᵇ ℝ, (((∫ x, f x ∂(Measure.dirac true)) -
      Real.log (∫ x, Real.exp (f x) ∂(Measure.dirac false)) : ℝ) : EReal)) = ⊤ := by
  rw [← klDiv_eq_iSup_boundedContinuous, klDiv_of_not_ac fun h => by
    have := h (s := {true}) (by simp)
    simp at this]
  simp

/--
info: 'MathlibExt.InformationTheory.DonskerVaradhan.klDiv_eq_iSup_boundedContinuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms klDiv_eq_iSup_boundedContinuous

end MathlibExtTest.InformationTheory.DonskerVaradhanBoundedContinuous
