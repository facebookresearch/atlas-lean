/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.LowerLebesgueSum
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

open MeasureTheory Set
open scoped ENNReal

-- An empty cell contributes zero even with the infinite cell infimum.
example : lowerLebesgueSum (Measure.dirac ()) (fun _ ↦ (∞ : ℝ≥0∞)) {∅} = 0 := by
  simp [lowerLebesgueSum]

-- Both summands have exactly the same set, so a proof requiring disjointness would not apply.
example (c : Fin 2 → ℝ≥0∞) : (∫⁻ x : Bool, (∑ i : Fin 2,
    ({true} : Set Bool).indicator (fun _ ↦ c i) x) ∂Measure.count) =
    ∑ i : Fin 2, c i * Measure.count ({true} : Set Bool) :=
  lintegral_sum_indicator_const Finset.univ (fun _ ↦ ({true} : Set Bool)) c
    (fun _ _ ↦ .singleton true)

-- A partial family that omits the point carrying the measure.
example {f : Bool → ℝ≥0∞} : lowerLebesgueSum (Measure.dirac true) f {{false}} ≤
    ∫⁻ x, f x ∂Measure.dirac true :=
  lowerLebesgueSum_le_lintegral f (fun _ _ ↦ .of_discrete) (by simp)

-- Splitting the two-point space into singleton cells is a genuine refinement.
example (f : Bool → ℝ≥0∞) : lowerLebesgueSum Measure.count f {univ} ≤
    lowerLebesgueSum Measure.count f {{false}, {true}} := by
  classical
  apply lowerLebesgueSum_mono_refinement f (fun _ _ ↦ .of_discrete) (by simp)
    (fun _ _ ↦ .of_discrete)
  · intro s hs t ht hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp_all [Function.onFun]
  · ext x
    cases x <;> simp
  · intro t _
    exact ⟨univ, by simp, subset_univ t⟩

-- The covering supremum can be infinite for an infinite-valued integrand on one atom.
example : (⨆ (P : Finset (Set Unit)) (_ : ∀ s ∈ P, MeasurableSet s)
    (_ : (P : Set (Set Unit)).PairwiseDisjoint id) (_ : ⋃ s ∈ P, s = univ),
    lowerLebesgueSum (Measure.dirac ()) (fun _ ↦ ∞) P) = ∞ := by
  rw [← lintegral_eq_iSup_lowerLebesgueSum, lintegral_const]
  simp
