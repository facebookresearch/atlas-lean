/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.PADE.Partition
import Mathlib.Tactic.NormNum

/-! # Tests for the rectangular PADE partition -/

open Set SignType Inclusion Domains.Biology.SystemsBiology.PADE

namespace PADEPartitionTest

/-- A single switch whose threshold coincides with a focal value. -/
private abbrev model : Model 1 1 where
  axis := fun _ ↦ 0
  θ := fun _ ↦ 1
  terms := fun _ ↦ 1
  κ := fun _ _ ↦ 1
  γ := fun _ ↦ 1
  rule := fun _ _ ↦ .input 0
  synthesis_pos := fun _ _ ↦ zero_lt_one
  decay_pos := fun _ ↦ zero_lt_one

example : model.focal 0 {0} = model.θ 0 := by
  simp [Model.focal, model]

-- At the cut the regulator is undetermined and the field contains both negative values and zero.
example : model.regulation 1 0 0 = .undetermined ∧ model.fieldAt 1 0 1 = Icc (-1) 0 := by
  unfold model
  norm_num [Model.regulation, evaluate, Model.switches, Model.fieldAt, Model.production,
    Model.active, Finset.sum_filter, IntervalBool.not, IntervalBool.isTrue]

-- Interval arithmetic leaves a switch and its complement undetermined at the cut.
example : evaluate (fun _ : Fin 1 ↦ .undetermined) (.and (.input 0) (.not (.input 0))) =
    .undetermined := rfl

example : model.band 0 1 = {1} := by
  have h : (1 : ℝ) ∈ model.cuts 0 := by
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  exact ((model.band_shape 0 1).resolve_right (fun r ↦ r.1 h)).2

example : model.fieldAt (fun _ ↦ 1 / 2) 0 (1 / 2) = {-(1 / 2)} := by
  have h : ∀ j, (1 / 2 : ℝ) ≠ model.θ j := by intro j; norm_num [model]
  rw [Model.fieldAt_off_threshold (M := model) (x := fun _ ↦ 1 / 2) h 0]
  unfold model
  norm_num [Cslib.Complexity.BooleanFormula.eval]

-- Restricting to a state space preserves the assertions on all its nonempty cells.
example (Ω : Set (Fin 1 → ℝ)) (D : Set Ω) (hD : D ∈ model.domains Ω)
    (x y : Ω) (hx : x ∈ D) (hy : y ∈ D) :
    sign '' model.fieldAt x.val 0 (x.val 0) = sign '' model.fieldAt y.val 0 (y.val 0) :=
  ((model.partition Ω).2.2 D hD).2 x hx y hy |>.2 0

end PADEPartitionTest
