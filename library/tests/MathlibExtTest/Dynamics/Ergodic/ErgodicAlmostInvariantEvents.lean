/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.Ergodic.ErgodicAlmostInvariantEvents

/-!
# Tests for `MathlibExt.Dynamics.Ergodic.ErgodicAlmostInvariantEvents`

The constant map to `true` on `Bool` with the Dirac measure at `true`: the criterion holds, so the
invariant sets are trivial, and the criterion applies to `{true}`, which is invariant only up to
the null set `{false}`.
-/

@[expose] public section

open MeasureTheory StatMech.ErgodicStructure
open scoped symmDiff

namespace MathlibExtTest.Dynamics.Ergodic.ErgodicAlmostInvariantEvents

/-- The constant map to `true` on `Bool` preserves the Dirac measure at `true`. -/
lemma measurePreserving_const_true :
    MeasurePreserving (fun _ : Bool => true) (Measure.dirac true) (Measure.dirac true) :=
  ⟨measurable_const, by rw [Measure.map_const, measure_univ, one_smul]⟩

-- Under the Dirac measure at `true` every measurable set has measure `0` or `1`, so the
-- criterion holds and the invariant sets of the constant map are trivial.
example : InvariantsTrivial (fun _ : Bool => true) (Measure.dirac true) := by
  refine (invariantsTrivial_iff_forall_measure_symmDiff_preimage_eq_zero
    measurePreserving_const_true).mpr fun B hB _ => ?_
  by_cases h : true ∈ B
  · right; simp [Measure.dirac_apply' _ hB, h]
  · left; simp [Measure.dirac_apply' _ hB, h]

-- `{true}` is not invariant: its preimage under the constant map is the whole space.
example : (fun _ : Bool => true) ⁻¹' ({true} : Set Bool) ≠ {true} := by
  intro h
  have : false ∈ (fun _ : Bool => true) ⁻¹' ({true} : Set Bool) := by simp
  rw [h] at this
  simp at this

-- `{true}` is invariant up to the null set `{false}`, so the criterion gives it measure `0` or
-- `1`.
example (h : InvariantsTrivial (fun _ : Bool => true) (Measure.dirac true)) :
    Measure.dirac true {true} = 0 ∨ Measure.dirac true {true} = 1 := by
  refine (invariantsTrivial_iff_forall_measure_symmDiff_preimage_eq_zero
    measurePreserving_const_true).mp h {true} (measurableSet_singleton true) ?_
  have : ((fun _ : Bool => true) ⁻¹' {true}) ∆ {true} = ({false} : Set Bool) := by
    ext b; cases b <;> simp [Set.mem_symmDiff]
  rw [this, Measure.dirac_apply' _ (measurableSet_singleton false)]
  simp

end MathlibExtTest.Dynamics.Ergodic.ErgodicAlmostInvariantEvents
