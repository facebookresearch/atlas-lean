/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.CesaroMixing
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section

/-!
# Tests for ergodicity as Cesàro mixing of events

Compile-time checks for `MathlibExt.Dynamics.Ergodic.tfae_cesaro_mixing`: a map that is ergodic in
the sense of Mathlib's `Ergodic` mixes any two measurable sets in the Cesàro sense, for a Dirac
measure on `Bool` the identity map meets the condition on invariant sets, and condition `3` gives
condition `1`.
-/

open MeasureTheory Filter StatMech.BirkhoffAE MathlibExt.Dynamics.Ergodic
open scoped Topology

namespace MathlibExtTest.Dynamics.Ergodic.CesaroMixing

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

-- Mathlib's `Ergodic` gives condition `1`, hence the Cesàro mixing of any two measurable sets.
example [IsProbabilityMeasure μ] (hE : Ergodic T μ) {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B)) / n) atTop
      (𝓝 (μ.real A * μ.real B)) := by
  have h := (tfae_cesaro_mixing hE.toMeasurePreserving).out 1 2
  exact h.1 (fun S hS hinv => hE.prob_eq_zero_or_one hS.nullMeasurableSet
    (by rw [isInvariantSet_iff_preimage_eq.1 hinv])) A B hA hB

-- Every measurable set has measure `0` or `1` for a Dirac measure, so the identity map on `Bool`
-- satisfies condition `1`, and condition `3` follows.
example {A : Set Bool} (hA : MeasurableSet A) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n,
        (Measure.dirac true).real ((id : Bool → Bool)^[k] ⁻¹' A ∩ A)) / n) atTop
      (𝓝 ((Measure.dirac true).real A ^ 2)) := by
  have h := (tfae_cesaro_mixing (MeasurePreserving.id (Measure.dirac true))).out 1 3
  refine h.1 (fun S hS _ => ?_) A hA
  rw [Measure.dirac_apply' _ hS]
  by_cases hS' : true ∈ S <;> simp [hS']

-- Condition `3` gives condition `1`: a measurable set with `T ⁻¹' A = A` has measure `0` or `1`.
example [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (h3 : ∀ A : Set X, MeasurableSet A →
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ A)) / n) atTop
        (𝓝 (μ.real A ^ 2)))
    {A : Set X} (hA : MeasurableSet A) (hinv : T ⁻¹' A = A) : μ A = 0 ∨ μ A = 1 := by
  have h := (tfae_cesaro_mixing hT).out 3 1
  exact h.1 h3 A hA (isInvariantSet_iff_preimage_eq.2 hinv)

end MathlibExtTest.Dynamics.Ergodic.CesaroMixing
