/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
import CSLibExt.Complexity.NPComplete.ThreeColorabilityMonopolarSat3DecPolyManyOneRedThreeColorabilityMonopolar

/-!
# Tests for the monopolar graph reduction
-/

open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityMonopolar
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp

-- A single polynomial map gives a decoded witness for every accepted input and
-- rules out every well-formed, colorable decoding for each rejected input.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    ∀ x, sat3Dec x = true ↔ ∃ i : ThreeColorabilityMonopolarInstance,
      bitDecode (f x) = some i ∧ WellFormed i ∧ ThreeColorabilityMonopolarFeasible i := by
  obtain ⟨f, hf, h⟩ := sat3Dec_polyManyOneRed_threeColorabilityMonopolar
  refine ⟨f, hf, fun x => ?_⟩
  rw [h x]
  cases he : bitDecode (α := ThreeColorabilityMonopolarInstance) (f x) <;>
    simp [threeColorabilityMonopolarDec, he]

-- A rejected input cannot produce a feasible graph if its decoding is well formed.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    ∀ x, sat3Dec x = false → ∀ i : ThreeColorabilityMonopolarInstance,
      bitDecode (f x) = some i → WellFormed i → ¬ ThreeColorabilityMonopolarFeasible i := by
  obtain ⟨f, hf, h⟩ := sat3Dec_polyManyOneRed_threeColorabilityMonopolar
  refine ⟨f, hf, ?_⟩
  intro x hx i hi hw hc
  rw [h x] at hx
  simp [threeColorabilityMonopolarDec, hi, hw, hc] at hx
